module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Doob $h$-Transform ODE Intertwining and Closed-Form Analytic Gittins Indices

This module formalizes the analytic measure-change (Doob $h$-transform) ODE theory and closed-form
Gittins index evaluations of Max-Olivier Hongler and Renaud Rivier, *An exact bandit model for the
risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `IsPositiveDoobHarmonic`, `isPositiveDoobHarmonic_iff`, `IsPositiveDoobHarmonic.contDiff_two`,
  `IsPositiveDoobHarmonic.discountedGenerator_eq_zero`,
  `IsPositiveDoobHarmonic.doobModifiedDrift_eq`,
  `IsPositiveDoobHarmonic.contDiff_one_doobModifiedDrift`,
  `IsPositiveDoobHarmonic.isDiffusiveArmCoeff`: strictly positive Doob harmonic combinations
  $F_\Gamma = p \varphi_\Gamma + q \eta_\Gamma > 0$ and $C^1$ regularity of the modified drift
  $m(x) = \mu(x) + \sigma^2 \partial_x \ln F_\Gamma(x)$.
* `discountedGenerator_mul_eq_doob`, `mul_discountedGenerator_div_eq`,
  `satisfiesHomogeneousBoundaryODE_mul_doob`, `lemma_first_technical_doobs`: exact operator
  intertwining between $\mathcal{L}_{\alpha, \Gamma}$ and $\mathcal{L}_{\alpha + \Gamma}$ and
  unconditional boundary decay of product ODE solutions via the elliptic maximum principle.
* `wronskian_div_one_eq`, `wronskian_div_pair_eq`, `gittinsAnalyticFormula_doob_eq`,
  `doobGittinsFormula_smul`, `gittinsAnalyticFormula_eq_doobGittinsFormula`: quotient Wronskian
  identities, rescaling invariance, 2D Wronskian basis uniqueness, and the analytic Doob-transform
  Gittins index representation.
* `driftedBmRateBeta_pos`, `driftedBm_satisfiesKaratzasDriftCondition`,
  `driftedBm_satisfiesHomogeneousBoundaryODE`, `driftedBm_analytic_gittins`: analytic
  Doob-transform Gittins index for drifted Brownian motion across all real drifts $\mu_0$.
* `dmpsDoobF`, `dmps_isPositiveDoobHarmonic`, `doobModifiedDrift_dmpsDoobF`,
  `dmps_satisfiesStrictKaratzasCondition`, `dmpsSum_satisfiesHomogeneousBoundaryODE`,
  `dmps_satisfiesHomogeneousBoundaryODE`, `doobGittinsFormula_dmps_eq`,
  `gittinsAnalyticFormula_dmps_eq`, `dmps_analytic_gittins`: closed-form analytic Gittins index of
  the non-Gaussian dynamic mean-preserving spread (DMPS) diffusion.

## Source correspondence

* `BAND_MR.tex:584-605` (`\label{FDEF}`, `\label{MODIFFU}`): `IsPositiveDoobHarmonic` and modified
  drift regularity.
* `BAND_MR.tex:631-696` (Lemma 3.2, `\label{LEM:FIRST-TECHNICAL-DOOBS}`):
  `mul_discountedGenerator_div_eq`, `discountedGenerator_mul_eq_doob`,
  `lemma_first_technical_doobs`.
* `BAND_MR.tex:700-745` (Lemma 3.3 `\label{LEM:SECOND-TECHNICAL-DOOBS}`, Eq. `\label{INTERRES}`,
  Theorem 3.1 `\label{THM:GITTINS-DOOBS}`): `wronskian_div_one_eq`, `wronskian_div_pair_eq`,
  `gittinsAnalyticFormula_doob_eq`, `gittinsAnalyticFormula_eq_doobGittinsFormula`.
* `BAND_MR.tex:757-823` (Corollary 3.4 `\label{CG4}`): `driftedBm_analytic_gittins`.
* `BAND_MR.tex:826-895` (Corollary 3.5 `\label{CG5}`): `dmps_analytic_gittins`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

/-! ### 1. Positive Doob harmonic functions and modified drift regularity -/

/-- A function $F : \mathbb{R} \to \mathbb{R}$ is a strictly positive Doob $\Gamma$-harmonic
function for $(\sigma, \mu, \Gamma)$ if $F(x) = p \varphi_\Gamma(x) + q \eta_\Gamma(x) > 0$ for
all $x \in \mathbb{R}$, where $(\varphi_\Gamma, \eta_\Gamma)$ solves the homogeneous boundary ODE
system for $\mathcal{L}_\Gamma$. -/
def IsPositiveDoobHarmonic (σ : ℝ) (μ : ℝ → ℝ) (Γ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ (p q : ℝ) (φΓ ηΓ : ℝ → ℝ), SatisfiesHomogeneousBoundaryODE σ μ Γ φΓ ηΓ ∧
    (∀ x, F x = p * φΓ x + q * ηΓ x) ∧ (∀ x, 0 < F x)

theorem isPositiveDoobHarmonic_def (σ : ℝ) (μ : ℝ → ℝ) (Γ : ℝ) (F : ℝ → ℝ) :
    IsPositiveDoobHarmonic σ μ Γ F = ∃ (p q : ℝ) (φΓ ηΓ : ℝ → ℝ),
      SatisfiesHomogeneousBoundaryODE σ μ Γ φΓ ηΓ ∧
        (∀ x, F x = p * φΓ x + q * ηΓ x) ∧ (∀ x, 0 < F x) := rfl

@[simp, grind =]
theorem isPositiveDoobHarmonic_iff {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ} :
    IsPositiveDoobHarmonic σ μ Γ F ↔ ∃ (p q : ℝ) (φΓ ηΓ : ℝ → ℝ),
      SatisfiesHomogeneousBoundaryODE σ μ Γ φΓ ηΓ ∧
        (∀ x, F x = p * φΓ x + q * ηΓ x) ∧ (∀ x, 0 < F x) := Iff.rfl

/-- Every positive Doob harmonic function is strictly positive everywhere. -/
theorem IsPositiveDoobHarmonic.pos {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) (x : ℝ) : 0 < F x := by
  rcases hF with ⟨_, _, _, _, -, -, hpos⟩; exact hpos x

/-- Every positive Doob harmonic function is nowhere vanishing. -/
theorem IsPositiveDoobHarmonic.ne_zero {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) (x : ℝ) : F x ≠ 0 := (hF.pos x).ne'

/-- Every positive Doob harmonic function is $C^2$ on $\mathbb{R}$. -/
theorem IsPositiveDoobHarmonic.contDiff_two {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) : ContDiff ℝ 2 F := by
  rcases hF with ⟨p, q, φΓ, ηΓ, hode, hFeq, -⟩
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, hη2, -, -, -, -, -⟩
  rw [funext hFeq]
  exact ((contDiff_const (c := p)).mul hφ2).add ((contDiff_const (c := q)).mul hη2)

/-- Every positive Doob harmonic function is differentiable on $\mathbb{R}$. -/
theorem IsPositiveDoobHarmonic.differentiable {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) : Differentiable ℝ F :=
  hF.contDiff_two.differentiable two_ne_zero

/-- Every positive Doob harmonic function is annihilated by $\mathcal{L}_\Gamma$. -/
theorem IsPositiveDoobHarmonic.discountedGenerator_eq_zero {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ}
    {F : ℝ → ℝ} (hF : IsPositiveDoobHarmonic σ μ Γ F) (x : ℝ) :
    discountedGenerator σ μ Γ F x = 0 := by
  rcases hF with ⟨p, q, φΓ, ηΓ, hode, hFeq, -⟩
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, hη2, hLφ, hLη, -, -, -⟩
  have hfun : F = (fun y ↦ p * φΓ y) + (fun y ↦ q * ηΓ y) := funext hFeq
  rw [hfun, discountedGenerator_add ((contDiff_const (c := p)).mul hφ2)
    ((contDiff_const (c := q)).mul hη2) x, discountedGenerator_const_mul,
    discountedGenerator_const_mul, hLφ x, hLη x]
  ring

/-- Logarithmic-derivative expansion of `doobModifiedDrift` for any differentiable nowhere-zero
profile $F$. -/
theorem doobModifiedDrift_eq_of_ne_zero (σ : ℝ) (μ : ℝ → ℝ) {F : ℝ → ℝ}
    (hFd : Differentiable ℝ F) (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    doobModifiedDrift σ μ F x = μ x + σ ^ 2 * (deriv F x / F x) := by
  rw [doobModifiedDrift_apply, ((hFd x).hasDerivAt.log (hFne x)).deriv]

/-- Pointwise evaluation $m(x) = \mu(x) + \sigma^2 \frac{F'(x)}{F(x)}$ of the Doob-modified drift
for a positive Doob harmonic function $F$. -/
theorem IsPositiveDoobHarmonic.doobModifiedDrift_eq {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) (x : ℝ) :
    doobModifiedDrift σ μ F x = μ x + σ ^ 2 * (deriv F x / F x) :=
  doobModifiedDrift_eq_of_ne_zero σ μ hF.differentiable hF.ne_zero x

/-- When the base drift $\mu$ is $C^1$, the Doob-modified drift $m = \mu + \sigma^2 (\ln F)'$ is
$C^1$ on $\mathbb{R}$. -/
theorem IsPositiveDoobHarmonic.contDiff_one_doobModifiedDrift {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ}
    {F : ℝ → ℝ} (hF : IsPositiveDoobHarmonic σ μ Γ F) (hμ : ContDiff ℝ 1 μ) :
    ContDiff ℝ 1 (doobModifiedDrift σ μ F) := by
  have hF2 : ContDiff ℝ (1 + 1) F := hF.contDiff_two
  have hdF : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF2).2.2
  rw [funext hF.doobModifiedDrift_eq]
  exact hμ.add ((contDiff_const (c := σ ^ 2)).mul
    (hdF.div (hF.contDiff_two.of_le one_le_two) hF.ne_zero))

/-- When $\sigma > 0$ and $\mu \in C^1(\mathbb{R})$, the Doob-modified drift and constant
volatility $\sigma$ form valid diffusive arm coefficients. -/
theorem IsPositiveDoobHarmonic.isDiffusiveArmCoeff {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) :
    IsDiffusiveArmCoeff (doobModifiedDrift σ μ F) (fun _ ↦ σ) := by
  rw [isDiffusiveArmCoeff_iff]
  refine ⟨hF.contDiff_one_doobModifiedDrift hμ, contDiff_const, fun _ ↦ hσ, ?_⟩
  rw [show deriv (fun _ : ℝ ↦ σ) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ σ]
  exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩

/-! ### 2. Operator intertwining and unconditional homogeneous ODE transform -/

private lemma deriv_deriv_mul_c2 {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) :
    deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have h1f : ContDiff ℝ (1 + 1) f := hf
  have h1g : ContDiff ℝ (1 + 1) g := hg
  have hd2f : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp h1f).2.2.differentiable one_ne_zero
  have hd2g : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp h1g).2.2.differentiable one_ne_zero
  have h1 : deriv (fun y ↦ f y * g y) = fun y ↦ deriv f y * g y + f y * deriv g y :=
    funext fun y ↦ deriv_fun_mul (hdf y) (hdg y)
  rw [h1, deriv_fun_add ((hd2f x).fun_mul (hdg x)) ((hdf x).fun_mul (hd2g x)),
    deriv_fun_mul (hd2f x) (hdg x), deriv_fun_mul (hdf x) (hd2g x)]
  ring

/-- General Leibniz-Doob identity decomposing $\mathcal{L}_{\alpha + \Gamma}[F \cdot v](x)$ into
$F(x)\,\mathcal{L}_{\alpha, \Gamma}[v](x) + v(x)\,\mathcal{L}_\Gamma[F](x)$ for $C^2$ functions
$F, v$ with $F$ nowhere zero. -/
theorem discountedGenerator_mul_decomp (σ : ℝ) (μ : ℝ → ℝ) (α Γ : ℝ) {F v : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hv : ContDiff ℝ 2 v) (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    discountedGenerator σ μ (α + Γ) (fun y ↦ F y * v y) x =
      F x * discountedGenerator σ (doobModifiedDrift σ μ F) α v x +
        v x * discountedGenerator σ μ Γ F x := by
  have hdF : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hdv : Differentiable ℝ v := hv.differentiable two_ne_zero
  rw [discountedGenerator_apply, discountedGenerator_apply, discountedGenerator_apply,
    doobModifiedDrift_eq_of_ne_zero σ μ hdF hFne x, deriv_fun_mul (hdF x) (hdv x),
    deriv_deriv_mul_c2 hF hv x]
  field_simp [hFne x]; ring

/-- Exact product intertwining identity: when $\mathcal{L}_\Gamma[F] = 0$ and $F \neq 0$,
$\mathcal{L}_{\alpha + \Gamma}[F \cdot v](x) = F(x)\,\mathcal{L}_{\alpha, \Gamma}[v](x)$. -/
theorem discountedGenerator_mul_eq_doob (σ : ℝ) (μ : ℝ → ℝ) (α Γ : ℝ) {F v : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hv : ContDiff ℝ 2 v) (hFne : ∀ x, F x ≠ 0)
    (hLF : ∀ x, discountedGenerator σ μ Γ F x = 0) (x : ℝ) :
    discountedGenerator σ μ (α + Γ) (fun y ↦ F y * v y) x =
      F x * discountedGenerator σ (doobModifiedDrift σ μ F) α v x := by
  rw [discountedGenerator_mul_decomp σ μ α Γ hF hv hFne x, hLF x, mul_zero, add_zero]

/-- Exact quotient intertwining identity: for $u, F \in C^2(\mathbb{R})$ with $F > 0$ and
$\mathcal{L}_\Gamma[F] = 0$,
$F(x)\,\mathcal{L}_{\alpha, \Gamma}[u / F](x) = \mathcal{L}_{\alpha + \Gamma}[u](x)$. -/
theorem mul_discountedGenerator_div_eq (σ : ℝ) (μ : ℝ → ℝ) (α Γ : ℝ) {u F : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hF : ContDiff ℝ 2 F) (hFpos : ∀ x, 0 < F x)
    (hLF : ∀ x, discountedGenerator σ μ Γ F x = 0) (x : ℝ) :
    F x * discountedGenerator σ (doobModifiedDrift σ μ F) α (fun y ↦ u y / F y) x =
      discountedGenerator σ μ (α + Γ) u x := by
  have hFne : ∀ y, F y ≠ 0 := fun y ↦ (hFpos y).ne'
  have hv : ContDiff ℝ 2 (fun y ↦ u y / F y) := hu.div hF hFne
  have h := discountedGenerator_mul_eq_doob σ μ α Γ hF hv hFne hLF x
  rwa [show (fun y ↦ F y * (u y / F y)) = u from funext fun y ↦ mul_div_cancel₀ _ (hFne y),
    eq_comm] at h

/-! #### Maximum-principle monotonicity, nonvanishing, and spatial reflection -/

private lemma discountedGenerator_nonpos_of_isLocalMax (σ : ℝ) (μ : ℝ → ℝ) (γ : ℝ) {w : ℝ → ℝ}
    {x₀ : ℝ} (hw : ContDiff ℝ 2 w) (hmax : IsLocalMax w x₀) :
    discountedGenerator σ μ γ w x₀ ≤ -γ * w x₀ := by
  rw [discountedGenerator_def]; linarith [itoGenerator_nonpos_of_isLocalMax μ (fun _ ↦ σ) hw hmax]

private lemma deriv_comp_neg (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    deriv (fun x ↦ f (-x)) = fun x ↦ -deriv f (-x) := by
  ext x
  have h : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    HasDerivAt.comp x (hf (-x)).hasDerivAt (hasDerivAt_neg x)
  simpa using h.deriv

private lemma discountedGenerator_comp_neg {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    discountedGenerator σ (fun y ↦ -μ (-y)) γ (fun y ↦ f (-y)) x =
      discountedGenerator σ μ γ f (-x) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have h1f : ContDiff ℝ (1 + 1) f := hf
  have hd2f : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp h1f).2.2.differentiable one_ne_zero
  have hd1 := deriv_comp_neg f hdf
  have hd2 : deriv (deriv (fun y ↦ f (-y))) x = deriv (deriv f) (-x) := by
    rw [hd1]
    have h : HasDerivAt (fun y ↦ -deriv f (-y)) (-(deriv (deriv f) (-x) * (-1))) x :=
      (HasDerivAt.comp x (hd2f (-x)).hasDerivAt (hasDerivAt_neg x)).neg
    simpa using h.deriv
  rw [discountedGenerator_apply, discountedGenerator_apply, hd2, congrFun hd1 x]; ring

private lemma wronskian_comp_neg {φ η : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (x : ℝ) :
    wronskian (fun y ↦ η (-y)) (fun y ↦ φ (-y)) x = wronskian φ η (-x) := by
  rw [wronskian_apply, wronskian_apply, congrFun (deriv_comp_neg η hη) x,
    congrFun (deriv_comp_neg φ hφ) x]; ring

private lemma satisfiesHomogeneousBoundaryODE_comp_neg {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    {φ η : ℝ → ℝ} (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) :
    SatisfiesHomogeneousBoundaryODE σ (fun y ↦ -μ (-y)) γ
      (fun y ↦ η (-y)) (fun y ↦ φ (-y)) := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with
    ⟨hφ2, hη2, hLφ, hLη, hW, hφ_top, hη_bot⟩
  rw [satisfiesHomogeneousBoundaryODE_iff]
  refine ⟨hη2.comp contDiff_neg, hφ2.comp contDiff_neg,
    fun x ↦ by rw [discountedGenerator_comp_neg hη2 x, hLη (-x)],
    fun x ↦ by rw [discountedGenerator_comp_neg hφ2 x, hLφ (-x)],
    fun x ↦ ?_, hη_bot.comp tendsto_neg_atTop_atBot, hφ_top.comp tendsto_neg_atBot_atTop⟩
  rw [wronskian_comp_neg (hφ2.differentiable two_ne_zero) (hη2.differentiable two_ne_zero) x]
  exact hW (-x)

private lemma abs_le_of_discountedGenerator_eq_zero_atTop {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    {φ : ℝ → ℝ} (hγ : 0 < γ) (hφ2 : ContDiff ℝ 2 φ)
    (hLφ : ∀ x, discountedGenerator σ μ γ φ x = 0) (hφ_top : Tendsto φ atTop (𝓝 0))
    {a y : ℝ} (hay : a ≤ y) : |φ y| ≤ |φ a| := by
  by_contra! hlt
  let ε : ℝ := (|φ a| + |φ y|) / 2
  have hε_def : ε = (|φ a| + |φ y|) / 2 := rfl
  have hε_pos : 0 < ε := by linarith [hε_def, abs_nonneg (φ a)]
  have ha_lt_ε : |φ a| < ε := by linarith [hε_def]
  have hev : ∀ᶠ x in atTop, |φ x| < ε := by
    filter_upwards [(Metric.tendsto_nhds.mp hφ_top) ε hε_pos] with x hx
    simpa [Real.dist_eq] using hx
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  let R : ℝ := max M (y + 1)
  have hyR : y < R := lt_of_lt_of_le (by linarith) (le_max_right M (y + 1))
  have haR : a < R := hay.trans_lt hyR
  have hφR : |φ R| < ε := hM R (le_max_left M (y + 1))
  have hbound : ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → (∀ x, discountedGenerator σ μ γ v x = 0) →
      v a ≤ ε → v R ≤ ε → v y ≤ ε := by
    intro v hv2 hLv hva hvR
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, left_mem_Icc.mpr haR.le⟩ hv2.continuous.continuousOn
    have hvy : v y ≤ v x₀ := hx₀_max ⟨hay, hyR.le⟩
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hax₀
    · exact hvy.trans hva
    · rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hx₀R
      · exact hvy.trans hvR
      · have hle := discountedGenerator_nonpos_of_isLocalMax σ μ γ hv2
          (hx₀_max.isLocalMax (Icc_mem_nhds hax₀ hx₀R))
        rw [hLv x₀] at hle
        exact hvy.trans ((by nlinarith : v x₀ ≤ 0).trans hε_pos.le)
  have h1 : φ y ≤ ε := hbound φ hφ2 hLφ ((le_abs_self _).trans ha_lt_ε.le)
    ((le_abs_self _).trans hφR.le)
  have h2 : -φ y ≤ ε := hbound (fun z ↦ -φ z) hφ2.neg
    (fun x ↦ by rw [show (fun z ↦ -φ z) = -φ from rfl, discountedGenerator_neg, hLφ x, neg_zero])
    ((neg_le_abs _).trans ha_lt_ε.le) ((neg_le_abs _).trans hφR.le)
  linarith [hε_def, abs_le.mpr ⟨by linarith, h1⟩]

/-- When $\gamma > 0$, $|\varphi|$ is nonincreasing on $\mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.left_abs_le {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hγ : 0 < γ) {a y : ℝ} (hay : a ≤ y) :
    |φ y| ≤ |φ a| := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, -, hLφ, -, -, hφ_top, -⟩
  exact abs_le_of_discountedGenerator_eq_zero_atTop hγ hφ2 hLφ hφ_top hay

/-- When $\gamma > 0$, $|\eta|$ is nondecreasing on $\mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.right_abs_le {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hγ : 0 < γ) {y a : ℝ} (hya : y ≤ a) :
    |η y| ≤ |η a| := by
  simpa using (satisfiesHomogeneousBoundaryODE_comp_neg hode).left_abs_le hγ (neg_le_neg hya)

/-- When $\gamma > 0$, $\varphi(x) \neq 0$ for every homogeneous boundary ODE pair. -/
theorem SatisfiesHomogeneousBoundaryODE.left_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hγ : 0 < γ) (x : ℝ) : φ x ≠ 0 := by
  intro hx0
  have hzero_on : ∀ y ≥ x, φ y = 0 := fun y hy ↦
    abs_nonpos_iff.mp ((hode.left_abs_le hγ hy).trans_eq (by rw [hx0, abs_zero]))
  have hev : φ =ᶠ[𝓝 (x + 1)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : x < x + 1)] with y hy using hzero_on y hy.le
  have hd : deriv φ (x + 1) = 0 := by rw [hev.deriv_eq, deriv_const]
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨-, -, -, -, hW, -, -⟩
  apply hW (x + 1); rw [wronskian_apply, hzero_on (x + 1) (by linarith), hd]; ring

/-- When $\gamma > 0$, $\eta(x) \neq 0$ for every homogeneous boundary ODE pair. -/
theorem SatisfiesHomogeneousBoundaryODE.right_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hγ : 0 < γ) (x : ℝ) : η x ≠ 0 := by
  simpa using (satisfiesHomogeneousBoundaryODE_comp_neg hode).left_ne_zero hγ (-x)

private lemma exists_pos_homog_atTop {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hγ : 0 < γ) :
    ∃ φ_pos : ℝ → ℝ, ContDiff ℝ 2 φ_pos ∧
      (∀ x, discountedGenerator σ μ γ φ_pos x = 0) ∧
      (∀ x, 0 < φ_pos x) ∧ Tendsto φ_pos atTop (𝓝 0) := by
  have hne : ∀ x, φ x ≠ 0 := hode.left_ne_zero hγ
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, -, hLφ, -, -, hφ_top, -⟩
  have hsame_sign : ∀ x, 0 < φ 0 * φ x := by
    intro x
    by_contra! hle
    have h0_mem : (0 : ℝ) ∈ uIcc (φ 0) (φ x) := by
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne (hne 0) with h0neg | h0pos
      · exact Or.inl ⟨h0neg.le, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, h0pos.le⟩
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hφ2.continuous.continuousOn h0_mem
    exact hne c hc
  rcases lt_or_gt_of_ne (hne 0) with h0neg | h0pos
  · refine ⟨fun y ↦ -φ y, hφ2.neg,
      fun x ↦ by rw [show (fun y ↦ -φ y) = -φ from rfl, discountedGenerator_neg, hLφ x, neg_zero],
      fun x ↦ neg_pos.mpr (by nlinarith [hsame_sign x]), ?_⟩
    simpa using hφ_top.neg
  · exact ⟨φ, hφ2, hLφ, fun x ↦ by nlinarith [hsame_sign x], hφ_top⟩

private lemma tendsto_mul_doob_atTop {σ : ℝ} {μ : ℝ → ℝ} {Γ α : ℝ} {F φαΓ ηαΓ : ℝ → ℝ}
    (hΓ : 0 < Γ) (hα : 0 < α) (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hode : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ μ F) α φαΓ ηαΓ) :
    Tendsto (fun x ↦ F x * φαΓ x) atTop (𝓝 0) := by
  rcases hF with ⟨p, q, φΓ, ηΓ, hodeΓ, hFeq, hFpos⟩
  have hF_harm : IsPositiveDoobHarmonic σ μ Γ F := ⟨p, q, φΓ, ηΓ, hodeΓ, hFeq, hFpos⟩
  obtain ⟨φΓ_pos, hφΓ2, hLφΓ, hφΓ_pos, hφΓ_top⟩ := exists_pos_homog_atTop hodeΓ hΓ
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφα2, -, hLφα, -, -, hφα_top, -⟩
  let u : ℝ → ℝ := fun x ↦ F x * φαΓ x
  have hu2 : ContDiff ℝ 2 u := hF_harm.contDiff_two.mul hφα2
  have hLu_sum : ∀ x, discountedGenerator σ μ (α + Γ) u x = 0 := fun x ↦ by
    rw [discountedGenerator_mul_eq_doob σ μ α Γ hF_harm.contDiff_two hφα2 hF_harm.ne_zero
      hF_harm.discountedGenerator_eq_zero x, hLφα x, mul_zero]
  have hLu_Γ : ∀ x, discountedGenerator σ μ Γ u x = α * u x := fun x ↦ by
    have hsum := hLu_sum x; rw [discountedGenerator_apply] at hsum ⊢; linarith
  let C₀ : ℝ := |u 0| / φΓ_pos 0
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg (abs_nonneg _) (hφΓ_pos 0).le
  have hbound_R : ∀ x R : ℝ, 0 ≤ x → x < R → |u x| ≤ |φαΓ R| * F x + C₀ * φΓ_pos x := by
    intro x R hx0 hxR
    have h0R : 0 < R := lt_of_le_of_lt hx0 hxR
    have hsign : ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → (∀ y, discountedGenerator σ μ Γ v y = α * v y) →
        v 0 ≤ |u 0| → v R ≤ |u R| → v x ≤ |φαΓ R| * F x + C₀ * φΓ_pos x := by
      intro v hv2 hLv hv0 hvR
      let f₁ : ℝ → ℝ := fun y ↦ |φαΓ R| * F y
      let f₂ : ℝ → ℝ := fun y ↦ C₀ * φΓ_pos y
      have hf₁2 : ContDiff ℝ 2 f₁ := (contDiff_const (c := |φαΓ R|)).mul hF_harm.contDiff_two
      have hf₂2 : ContDiff ℝ 2 f₂ := (contDiff_const (c := C₀)).mul hφΓ2
      have hv_sub : ContDiff ℝ 2 (v - f₁) := hv2.sub hf₁2
      let w : ℝ → ℝ := (v - f₁) - f₂
      have hw2 : ContDiff ℝ 2 w := hv_sub.sub hf₂2
      have hw0 : w 0 ≤ 0 := by
        have hC0 : C₀ * φΓ_pos 0 = |u 0| := div_mul_cancel₀ |u 0| (hφΓ_pos 0).ne'
        have hnn : 0 ≤ |φαΓ R| * F 0 := mul_nonneg (abs_nonneg _) (hFpos 0).le
        change v 0 - |φαΓ R| * F 0 - C₀ * φΓ_pos 0 ≤ 0; linarith
      have hwR : w R ≤ 0 := by
        have huR : |u R| = |φαΓ R| * F R := by
          dsimp [u]; rw [abs_mul, abs_of_pos (hFpos R), mul_comm]
        have hnn : 0 ≤ C₀ * φΓ_pos R := mul_nonneg hC₀_nonneg (hφΓ_pos R).le
        change v R - |φαΓ R| * F R - C₀ * φΓ_pos R ≤ 0; linarith
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.mpr h0R.le⟩ hw2.continuous.continuousOn
      have hwx : w x ≤ w x₀ := hx₀_max ⟨hx0, hxR.le⟩
      have hwx₀_nonpos : w x₀ ≤ 0 := by
        by_contra! hw_pos
        have hx₀_ne_0 : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 (by rintro rfl; linarith)
        have hx₀_ne_R : x₀ < R := lt_of_le_of_ne hx₀_mem.2 (by rintro rfl; linarith)
        have hmax_gen := discountedGenerator_nonpos_of_isLocalMax σ μ Γ hw2
          (hx₀_max.isLocalMax (Icc_mem_nhds hx₀_ne_0 hx₀_ne_R))
        have hLw : discountedGenerator σ μ Γ w x₀ = α * v x₀ := by
          rw [discountedGenerator_sub hv_sub hf₂2 x₀, discountedGenerator_sub hv2 hf₁2 x₀,
            discountedGenerator_const_mul, discountedGenerator_const_mul, hLv x₀,
            hF_harm.discountedGenerator_eq_zero x₀, hLφΓ x₀]
          ring
        have hv_pos : 0 < v x₀ := by
          have h1 : 0 ≤ f₁ x₀ := mul_nonneg (abs_nonneg _) (hFpos x₀).le
          have h2 : 0 ≤ f₂ x₀ := mul_nonneg hC₀_nonneg (hφΓ_pos x₀).le
          change 0 < v x₀ - f₁ x₀ - f₂ x₀ at hw_pos; linarith
        rw [hLw] at hmax_gen; nlinarith [mul_pos hα hv_pos]
      have hwx_nonpos : w x ≤ 0 := hwx.trans hwx₀_nonpos
      change v x - |φαΓ R| * F x - C₀ * φΓ_pos x ≤ 0 at hwx_nonpos; linarith
    have h1 : u x ≤ |φαΓ R| * F x + C₀ * φΓ_pos x :=
      hsign u hu2 hLu_Γ (le_abs_self _) (le_abs_self _)
    have h2 : -u x ≤ |φαΓ R| * F x + C₀ * φΓ_pos x :=
      hsign (fun z ↦ -u z) hu2.neg
        (fun y ↦ by rw [show (fun z ↦ -u z) = -u from rfl, discountedGenerator_neg, hLu_Γ y]; ring)
        (neg_le_abs _) (neg_le_abs _)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hbound : ∀ x : ℝ, 0 ≤ x → |u x| ≤ C₀ * φΓ_pos x := fun x hx0 ↦ by
    have htendR : Tendsto (fun R ↦ ‖φαΓ R‖ * F x + C₀ * φΓ_pos x) atTop
        (𝓝 (‖(0 : ℝ)‖ * F x + C₀ * φΓ_pos x)) :=
      ((hφα_top.norm).mul_const (F x)).add tendsto_const_nhds
    simp only [norm_zero, zero_mul, zero_add, Real.norm_eq_abs] at htendR
    have hev : ∀ᶠ R in atTop, |u x| ≤ |φαΓ R| * F x + C₀ * φΓ_pos x := by
      filter_upwards [Ioi_mem_atTop x] with R hR using hbound_R x R hx0 hR
    exact ge_of_tendsto htendR hev
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hφΓ_top.const_mul C₀)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs]; exact hbound x hx

private lemma isPositiveDoobHarmonic_comp_neg {σ : ℝ} {μ : ℝ → ℝ} {Γ : ℝ} {F : ℝ → ℝ}
    (hF : IsPositiveDoobHarmonic σ μ Γ F) :
    IsPositiveDoobHarmonic σ (fun y ↦ -μ (-y)) Γ (fun y ↦ F (-y)) := by
  rcases hF with ⟨p, q, φΓ, ηΓ, hode, hFeq, hFpos⟩
  exact ⟨q, p, fun y ↦ ηΓ (-y), fun y ↦ φΓ (-y), satisfiesHomogeneousBoundaryODE_comp_neg hode,
    fun x ↦ by dsimp; rw [hFeq (-x)]; ring, fun x ↦ hFpos (-x)⟩

private lemma doobModifiedDrift_comp_neg (σ : ℝ) (μ : ℝ → ℝ) {F : ℝ → ℝ}
    (hFd : Differentiable ℝ F) (hFne : ∀ x, F x ≠ 0) :
    doobModifiedDrift σ (fun y ↦ -μ (-y)) (fun y ↦ F (-y)) =
      fun x ↦ -doobModifiedDrift σ μ F (-x) := by
  ext x
  have hd_neg : Differentiable ℝ (fun y ↦ F (-y)) := hFd.comp differentiable_neg
  rw [doobModifiedDrift_eq_of_ne_zero σ _ hd_neg (fun y ↦ hFne (-y)) x,
    doobModifiedDrift_eq_of_ne_zero σ μ hFd hFne (-x), congrFun (deriv_comp_neg F hFd) x]
  ring

/-- Product Wronskian identity $W[F \varphi, F \eta](x) = F(x)^2 W[\varphi, \eta](x)$. -/
theorem wronskian_mul_pair_eq {φ η F : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (hF : Differentiable ℝ F) (x : ℝ) :
    wronskian (fun y ↦ F y * φ y) (fun y ↦ F y * η y) x = (F x) ^ 2 * wronskian φ η x := by
  rw [wronskian_apply, wronskian_apply, deriv_fun_mul (hF x) (hφ x), deriv_fun_mul (hF x) (hη x)]
  ring

/-- Multiplying a homogeneous boundary ODE pair $(\varphi_{\alpha, \Gamma}, \eta_{\alpha, \Gamma})$
for the Doob-modified drift by a positive Doob harmonic function $F$ yields a homogeneous boundary
ODE pair $(F \varphi_{\alpha, \Gamma}, F \eta_{\alpha, \Gamma})$ for
$\mathcal{L}_{\alpha + \Gamma}$, with zero drift-growth assumptions. -/
theorem satisfiesHomogeneousBoundaryODE_mul_doob {σ : ℝ} {μ : ℝ → ℝ} {Γ α : ℝ}
    {F φαΓ ηαΓ : ℝ → ℝ} (hΓ : 0 < Γ) (hα : 0 < α) (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hode : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ μ F) α φαΓ ηαΓ) :
    SatisfiesHomogeneousBoundaryODE σ μ (α + Γ)
      (fun x ↦ F x * φαΓ x) (fun x ↦ F x * ηαΓ x) := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφα2, hηα2, hLφα, hLηα, hW, -, -⟩
  have hbot : Tendsto (fun x ↦ F x * ηαΓ x) atBot (𝓝 0) := by
    have hode_neg := satisfiesHomogeneousBoundaryODE_comp_neg hode
    rw [← doobModifiedDrift_comp_neg σ μ hF.differentiable hF.ne_zero] at hode_neg
    have htop_neg := tendsto_mul_doob_atTop hΓ hα (isPositiveDoobHarmonic_comp_neg hF) hode_neg
    simpa [Function.comp_def] using htop_neg.comp tendsto_neg_atBot_atTop
  rw [satisfiesHomogeneousBoundaryODE_iff]
  refine ⟨hF.contDiff_two.mul hφα2, hF.contDiff_two.mul hηα2,
    fun x ↦ by
      rw [discountedGenerator_mul_eq_doob σ μ α Γ hF.contDiff_two hφα2 hF.ne_zero
        hF.discountedGenerator_eq_zero x, hLφα x, mul_zero],
    fun x ↦ by
      rw [discountedGenerator_mul_eq_doob σ μ α Γ hF.contDiff_two hηα2 hF.ne_zero
        hF.discountedGenerator_eq_zero x, hLηα x, mul_zero],
    fun x ↦ ?_, tendsto_mul_doob_atTop hΓ hα hF hode, hbot⟩
  rw [wronskian_mul_pair_eq (hφα2.differentiable two_ne_zero) (hηα2.differentiable two_ne_zero)
    hF.differentiable x]
  exact mul_ne_zero (pow_ne_zero 2 (hF.ne_zero x)) (hW x)

/-- First technical Doob-transform lemma: for any positive $\Gamma, \alpha > 0$, positive Doob
harmonic function $F$, and homogeneous boundary ODE pair $(\varphi_{\alpha, \Gamma},
\eta_{\alpha, \Gamma})$ of the modified generator $\mathcal{L}_{\alpha, \Gamma}$, there exists a
homogeneous boundary ODE pair $(\varphi_{\alpha + \Gamma}, \eta_{\alpha + \Gamma})$ of
$\mathcal{L}_{\alpha + \Gamma}$ such that
$\varphi_{\alpha, \Gamma} = \varphi_{\alpha + \Gamma} / F$ and
$\eta_{\alpha, \Gamma} = \eta_{\alpha + \Gamma} / F$ everywhere on $\mathbb{R}$. -/
theorem lemma_first_technical_doobs {σ : ℝ} {μ : ℝ → ℝ} {Γ α : ℝ} {F φαΓ ηαΓ : ℝ → ℝ}
    (hΓ : 0 < Γ) (hα : 0 < α) (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hode : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ μ F) α φαΓ ηαΓ) :
    ∃ φ_sum η_sum : ℝ → ℝ,
      SatisfiesHomogeneousBoundaryODE σ μ (α + Γ) φ_sum η_sum ∧
        (∀ x, φαΓ x = φ_sum x / F x) ∧ (∀ x, ηαΓ x = η_sum x / F x) :=
  ⟨fun x ↦ F x * φαΓ x, fun x ↦ F x * ηαΓ x,
    satisfiesHomogeneousBoundaryODE_mul_doob hΓ hα hF hode,
    fun x ↦ (mul_div_cancel_left₀ (φαΓ x) (hF.ne_zero x)).symm,
    fun x ↦ (mul_div_cancel_left₀ (ηαΓ x) (hF.ne_zero x)).symm⟩

/-! ### 3. Quotient Wronskian identities and analytic measure-change Gittins theorem -/

/-- First quotient Wronskian identity: $W[\varphi / F, 1](x) = \frac{W[\varphi, F](x)}{F(x)^2}$. -/
theorem wronskian_div_one_eq {φ F : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hF : Differentiable ℝ F)
    (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    wronskian (fun y ↦ φ y / F y) (fun _ ↦ 1) x = wronskian φ F x / (F x) ^ 2 := by
  have hdφ : deriv (fun y ↦ φ y / F y) x = (deriv φ x * F x - φ x * deriv F x) / F x ^ 2 :=
    ((hφ x).hasDerivAt.div (hF x).hasDerivAt (hFne x)).deriv
  rw [wronskian_one_right, wronskian_apply, hdφ]; ring

/-- Second quotient Wronskian identity:
$W[\varphi / F, \eta / F](x) = \frac{W[\varphi, \eta](x)}{F(x)^2}$. -/
theorem wronskian_div_pair_eq {φ η F : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (hF : Differentiable ℝ F) (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    wronskian (fun y ↦ φ y / F y) (fun y ↦ η y / F y) x = wronskian φ η x / (F x) ^ 2 := by
  have hdφ : deriv (fun y ↦ φ y / F y) x = (deriv φ x * F x - φ x * deriv F x) / F x ^ 2 :=
    ((hφ x).hasDerivAt.div (hF x).hasDerivAt (hFne x)).deriv
  have hdη : deriv (fun y ↦ η y / F y) x = (deriv η x * F x - η x * deriv F x) / F x ^ 2 :=
    ((hη x).hasDerivAt.div (hF x).hasDerivAt (hFne x)).deriv
  rw [wronskian_apply, wronskian_apply, hdφ, hdη]
  field_simp [hFne x]; ring

/-- Converse quotient ODE constructor: dividing a homogeneous boundary ODE pair of
$\mathcal{L}_{\alpha + \Gamma}$ by $F$ solves the homogeneous ODE system for
$\mathcal{L}_{\alpha, \Gamma}$ whenever the boundary limits at $\pm\infty$ vanish. -/
theorem satisfiesHomogeneousBoundaryODE_div_doob {σ : ℝ} {μ : ℝ → ℝ} {Γ α : ℝ}
    {F φ_sum η_sum : ℝ → ℝ} (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hode : SatisfiesHomogeneousBoundaryODE σ μ (α + Γ) φ_sum η_sum)
    (htop : Tendsto (fun x ↦ φ_sum x / F x) atTop (𝓝 0))
    (hbot : Tendsto (fun x ↦ η_sum x / F x) atBot (𝓝 0)) :
    SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ μ F) α
      (fun x ↦ φ_sum x / F x) (fun x ↦ η_sum x / F x) := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, hη2, hLφ, hLη, hW, -, -⟩
  rw [satisfiesHomogeneousBoundaryODE_iff]
  refine ⟨hφ2.div hF.contDiff_two hF.ne_zero, hη2.div hF.contDiff_two hF.ne_zero,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, htop, hbot⟩
  · have h := mul_discountedGenerator_div_eq σ μ α Γ hφ2 hF.contDiff_two hF.pos
      hF.discountedGenerator_eq_zero x
    rw [hLφ x] at h; exact (mul_eq_zero.mp h).resolve_left (hF.ne_zero x)
  · have h := mul_discountedGenerator_div_eq σ μ α Γ hη2 hF.contDiff_two hF.pos
      hF.discountedGenerator_eq_zero x
    rw [hLη x] at h; exact (mul_eq_zero.mp h).resolve_left (hF.ne_zero x)
  · rw [wronskian_div_pair_eq (hφ2.differentiable two_ne_zero) (hη2.differentiable two_ne_zero)
      hF.differentiable hF.ne_zero x]
    exact div_ne_zero (hW x) (pow_ne_zero 2 (hF.ne_zero x))

/-- Cancellation of $F(x)^2$ in the Wronskian prefactor ratio
$\frac{W[\varphi/F, \eta/F](x)}{W[\varphi/F, 1](x)} =
\frac{W[\varphi, \eta](x)}{W[\varphi, F](x)}$. -/
theorem wronskian_div_ratio_eq {φ η F : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (hF : Differentiable ℝ F) (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    wronskian (fun y ↦ φ y / F y) (fun y ↦ η y / F y) x /
        wronskian (fun y ↦ φ y / F y) (fun _ ↦ 1) x =
      wronskian φ η x / wronskian φ F x := by
  rw [wronskian_div_pair_eq hφ hη hF hFne x, wronskian_div_one_eq hφ hF hFne x]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (hFne x)) (wronskian φ η x) (wronskian φ F x)

/-- Pointwise Doob integrand identity transforming $\frac{2 h (\varphi / F)}{\sigma^2 W[\varphi / F,
\eta / F]}$ into $\frac{2 h \varphi F}{\sigma^2 W[\varphi, \eta]}$. -/
theorem doob_resolvent_integrand_eq (σ : ℝ) (h : ℝ → ℝ) {φ η F : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hη : Differentiable ℝ η) (hF : Differentiable ℝ F)
    (hFne : ∀ x, F x ≠ 0) (s : ℝ) :
    (2 * h s * (φ s / F s)) /
        (σ ^ 2 * wronskian (fun y ↦ φ y / F y) (fun y ↦ η y / F y) s) =
      (2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s) := by
  rw [wronskian_div_pair_eq hφ hη hF hFne s]
  calc
    (2 * h s * (φ s / F s)) / (σ ^ 2 * (wronskian φ η s / (F s) ^ 2))
        = (2 * h s * φ s * ((F s)⁻¹ * (F s) ^ 2)) * (σ ^ 2 * wronskian φ η s)⁻¹ := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    _ = (2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s) := by
          rw [sq, inv_mul_cancel_left₀ (hFne s), div_eq_mul_inv]

/-- Direct quotient-to-Doob identity: `gittinsAnalyticFormula` on $(\varphi / F, \eta / F)$
coincides with `doobGittinsFormula` on $(\varphi, \eta, F)$. -/
theorem gittinsAnalyticFormula_doob_eq (σ : ℝ) (h : ℝ → ℝ) {φ η F : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hη : Differentiable ℝ η) (hF : Differentiable ℝ F)
    (hFne : ∀ x, F x ≠ 0) (x : ℝ) :
    gittinsAnalyticFormula σ h (fun y ↦ φ y / F y) (fun y ↦ η y / F y) x =
      doobGittinsFormula σ h φ η F x := by
  rw [gittinsAnalyticFormula_apply, resolventIntegralUpper_apply, doobGittinsFormula_apply,
    wronskian_div_ratio_eq hφ hη hF hFne x]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
    doob_resolvent_integrand_eq σ h hφ hη hF hFne s

private lemma wronskian_const_mul_left (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    wronskian (fun y ↦ c * f y) g x = c * wronskian f g x := by
  rw [wronskian_apply, wronskian_apply, deriv_const_mul_field c]; ring

private lemma wronskian_const_mul_right (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    wronskian f (fun y ↦ c * g y) x = c * wronskian f g x := by
  rw [wronskian_apply, wronskian_apply, deriv_const_mul_field c]; ring

/-- Invariance of `doobGittinsFormula` under nonzero scalar rescalings $(c_1 \varphi, c_2 \eta)$. -/
theorem doobGittinsFormula_smul (σ : ℝ) (h φ η F : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    doobGittinsFormula σ h (c₁ • φ) (c₂ • η) F x = doobGittinsFormula σ h φ η F x := by
  have hw1 : ∀ s, wronskian (c₁ • φ) (c₂ • η) s = c₁ * c₂ * wronskian φ η s := fun s ↦ by
    change wronskian (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) s = _
    rw [wronskian_const_mul_left, wronskian_const_mul_right]; ring
  have hw2 : wronskian (c₁ • φ) F x = c₁ * wronskian φ F x := wronskian_const_mul_left c₁ φ F x
  have hratio : wronskian (c₁ • φ) (c₂ • η) x / wronskian (c₁ • φ) F x =
      c₂ * (wronskian φ η x / wronskian φ F x) := by
    rw [hw1 x, hw2, mul_assoc c₁ c₂, mul_div_mul_left _ _ hc₁, mul_div_assoc]
  have hint : (fun s ↦ (2 * h s * (c₁ • φ) s * F s) / (σ ^ 2 * wronskian (c₁ • φ) (c₂ • η) s)) =
      fun s ↦ c₂⁻¹ * ((2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s)) := by
    ext s; rw [hw1 s, Pi.smul_apply, smul_eq_mul]
    calc
      (2 * h s * (c₁ * φ s) * F s) / (σ ^ 2 * (c₁ * c₂ * wronskian φ η s))
          = (c₁ * (2 * h s * φ s * F s)) / (c₁ * (c₂ * (σ ^ 2 * wronskian φ η s))) := by ring_nf
      _ = (2 * h s * φ s * F s) / (c₂ * (σ ^ 2 * wronskian φ η s)) := mul_div_mul_left _ _ hc₁
      _ = c₂⁻¹ * ((2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  rw [doobGittinsFormula_apply, doobGittinsFormula_apply, hratio, hint, integral_const_mul,
    show c₂ * (wronskian φ η x / wronskian φ F x) *
        (c₂⁻¹ * ∫ s in Ioi x, 2 * h s * φ s * F s / (σ ^ 2 * wronskian φ η s)) =
      (c₂ * c₂⁻¹) * ((wronskian φ η x / wronskian φ F x) *
        ∫ s in Ioi x, 2 * h s * φ s * F s / (σ ^ 2 * wronskian φ η s)) by ring,
    mul_inv_cancel₀ hc₂, one_mul]

private lemma gittinsAnalyticFormula_eq_doob_one (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φ η x = doobGittinsFormula σ h φ η (fun _ ↦ 1) x := by
  simp only [gittinsAnalyticFormula_apply, resolventIntegralUpper_apply, doobGittinsFormula_apply,
    mul_one]

/-- Invariance of `gittinsAnalyticFormula` under nonzero scalar rescalings
$(c_1 \varphi, c_2 \eta)$. -/
theorem gittinsAnalyticFormula_smul (σ : ℝ) (h φ η : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    gittinsAnalyticFormula σ h (c₁ • φ) (c₂ • η) x = gittinsAnalyticFormula σ h φ η x := by
  rw [gittinsAnalyticFormula_eq_doob_one, gittinsAnalyticFormula_eq_doob_one]
  exact doobGittinsFormula_smul σ h φ η (fun _ ↦ 1) hc₁ hc₂ x

/-! #### Two-dimensional Wronskian basis and boundary-decay uniqueness -/

/-- When $\sigma > 0$ and $\mu$ is continuous, any $C^2$ solution $u$ of
$\mathcal{L}_\gamma[u] = 0$ is a linear combination $c_1 \varphi + c_2 \eta$ of any homogeneous
boundary ODE pair $(\varphi, \eta)$. -/
theorem discountedGenerator_solution_eq_linear_comb {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    {φ η u : ℝ → ℝ} (hσ : 0 < σ) (hμ : Continuous μ)
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hu2 : ContDiff ℝ 2 u)
    (hLu : ∀ x, discountedGenerator σ μ γ u x = 0) :
    ∃ c₁ c₂ : ℝ, ∀ x, u x = c₁ * φ x + c₂ * η x := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨hφ2, hη2, hLφ, hLη, hW, -, -⟩
  let c₁ : ℝ := wronskian u η 0 / wronskian φ η 0
  let c₂ : ℝ := wronskian φ u 0 / wronskian φ η 0
  refine ⟨c₁, c₂, fun x ↦ ?_⟩
  let g₁ : ℝ → ℝ := fun z ↦ c₁ * φ z
  let g₂ : ℝ → ℝ := fun z ↦ c₂ * η z
  have hg₁2 : ContDiff ℝ 2 g₁ := (contDiff_const (c := c₁)).mul hφ2
  have hg₂2 : ContDiff ℝ 2 g₂ := (contDiff_const (c := c₂)).mul hη2
  have hg_sum : ContDiff ℝ 2 (g₁ + g₂) := hg₁2.add hg₂2
  let v : ℝ → ℝ := u - (g₁ + g₂)
  have hv2 : ContDiff ℝ 2 v := hu2.sub hg_sum
  have hLv : ∀ y, discountedGenerator σ μ γ v y = 0 := fun y ↦ by
    rw [discountedGenerator_sub hu2 hg_sum y, discountedGenerator_add hg₁2 hg₂2 y,
      discountedGenerator_const_mul, discountedGenerator_const_mul, hLu y, hLφ y, hLη y]
    ring
  have hW0 : wronskian φ η 0 ≠ 0 := hW 0
  have hv0 : v 0 = 0 := by
    change u 0 - (c₁ * φ 0 + c₂ * η 0) = 0
    dsimp only [c₁, c₂]; field_simp [hW0]; simp only [wronskian_apply]; ring
  have hdv0 : deriv v 0 = 0 := by
    have hdv_eq : deriv v 0 = deriv u 0 - (c₁ * deriv φ 0 + c₂ * deriv η 0) :=
      ((hu2.differentiable two_ne_zero 0).hasDerivAt.sub
        (((hφ2.differentiable two_ne_zero 0).hasDerivAt.const_mul c₁).add
          ((hη2.differentiable two_ne_zero 0).hasDerivAt.const_mul c₂))).deriv
    rw [hdv_eq]; dsimp only [c₁, c₂]; field_simp [hW0]; simp only [wronskian_apply]; ring
  let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := π₂.prod ((2 * γ / σ ^ 2) • π₁)
  let A₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-(2 / σ ^ 2) • π₂)
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦ A₀ + μ t • A₁
  have hM : Continuous M := continuous_const.add (hμ.smul continuous_const)
  let w : ℝ → ℝ × ℝ := fun t ↦ (v t, deriv v t)
  have hdv : Differentiable ℝ v := hv2.differentiable two_ne_zero
  have h1v : ContDiff ℝ (1 + 1) v := hv2
  have hd2v : Differentiable ℝ (deriv v) :=
    (contDiff_succ_iff_deriv.mp h1v).2.2.differentiable one_ne_zero
  have hw : ∀ t, HasDerivAt w (M t (w t)) t := fun t ↦ by
    have hgen := hLv t; rw [discountedGenerator_apply] at hgen
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hdd : deriv (deriv v) t = (2 * γ / σ ^ 2) * v t + μ t * (-(2 / σ ^ 2) * deriv v t) := by
      field_simp [hσ2] at hgen ⊢; linarith
    refine (HasDerivAt.prodMk (hdv t).hasDerivAt (hd2v t).hasDerivAt).congr_deriv ?_
    ext <;> simp [M, A₀, A₁, π₁, π₂, w, hdd]
  have heq := eq_linearPropagator_apply hM hw x 0
  rw [show w 0 = 0 from Prod.ext hv0 hdv0, map_zero] at heq
  have hvx : v x = 0 := congrArg Prod.fst heq
  change u x - (c₁ * φ x + c₂ * η x) = 0 at hvx; linarith

/-- Unconditional positive-half-line decay uniqueness: for $\sigma > 0$, $\gamma > 0$, and
continuous $\mu$, every $C^2$ solution $u$ of $\mathcal{L}_\gamma[u] = 0$ satisfying
$\lim_{x \to +\infty} u(x) = 0$ is a scalar multiple of $\varphi$. -/
theorem eq_const_mul_left_of_tendsto_atTop {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η u : ℝ → ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hμ : Continuous μ)
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hu2 : ContDiff ℝ 2 u)
    (hLu : ∀ x, discountedGenerator σ μ γ u x = 0) (hu_top : Tendsto u atTop (𝓝 0)) :
    ∃ c₁ : ℝ, ∀ x, u x = c₁ * φ x := by
  obtain ⟨c₁, c₂, hcomb⟩ := discountedGenerator_solution_eq_linear_comb hσ hμ hode hu2 hLu
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode with ⟨-, -, -, -, -, hφ_top, -⟩
  have hc₂_lim : Tendsto (fun x ↦ c₂ * η x) atTop (𝓝 0) := by
    rw [show (fun x ↦ c₂ * η x) = fun x ↦ u x - c₁ * φ x from funext fun x ↦ by rw [hcomb x]; ring]
    simpa using hu_top.sub (hφ_top.const_mul c₁)
  have hc₂_zero : c₂ = 0 := by
    by_contra hc₂_ne
    have hpos : 0 < |c₂| * |η 0| :=
      mul_pos (abs_pos.mpr hc₂_ne) (abs_pos.mpr (hode.right_ne_zero hγ 0))
    have hlim_abs : Tendsto (fun x ↦ |c₂| * |η x|) atTop (𝓝 0) := by
      simpa [abs_mul] using hc₂_lim.norm
    have hev : ∀ᶠ x in atTop, |c₂| * |η 0| ≤ |c₂| * |η x| := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
      exact mul_le_mul_of_nonneg_left (hode.right_abs_le hγ hx) (abs_nonneg c₂)
    linarith [ge_of_tendsto hlim_abs hev]
  exact ⟨c₁, fun x ↦ by rw [hcomb x, hc₂_zero, zero_mul, add_zero]⟩

/-- Unconditional negative-half-line decay uniqueness: for $\sigma > 0$, $\gamma > 0$, and
continuous $\mu$, every $C^2$ solution $v$ of $\mathcal{L}_\gamma[v] = 0$ satisfying
$\lim_{x \to -\infty} v(x) = 0$ is a scalar multiple of $\eta$. -/
theorem eq_const_mul_right_of_tendsto_atBot {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ η v : ℝ → ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hμ : Continuous μ)
    (hode : SatisfiesHomogeneousBoundaryODE σ μ γ φ η) (hv2 : ContDiff ℝ 2 v)
    (hLv : ∀ x, discountedGenerator σ μ γ v x = 0) (hv_bot : Tendsto v atBot (𝓝 0)) :
    ∃ c₂ : ℝ, ∀ x, v x = c₂ * η x := by
  have hμ_neg : Continuous (fun y ↦ -μ (-y)) := (hμ.comp continuous_neg).neg
  have hv_neg2 : ContDiff ℝ 2 (fun y ↦ v (-y)) := hv2.comp contDiff_neg
  obtain ⟨c₂, hc₂⟩ := eq_const_mul_left_of_tendsto_atTop hσ hγ hμ_neg
    (satisfiesHomogeneousBoundaryODE_comp_neg hode) hv_neg2
    (fun x ↦ by rw [discountedGenerator_comp_neg hv2 x, hLv (-x)])
    (hv_bot.comp tendsto_neg_atTop_atBot)
  exact ⟨c₂, fun x ↦ by simpa using hc₂ (-x)⟩

/-- Any two homogeneous boundary ODE pairs for the same $(\sigma, \mu, \gamma)$ with $\sigma > 0$,
$\gamma > 0$, and continuous $\mu$ yield identical `gittinsAnalyticFormula` values everywhere. -/
theorem gittinsAnalyticFormula_congr_ode {σ : ℝ} {μ : ℝ → ℝ} {γ : ℝ} {φ₁ η₁ φ₂ η₂ : ℝ → ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hμ : Continuous μ)
    (hode₁ : SatisfiesHomogeneousBoundaryODE σ μ γ φ₁ η₁)
    (hode₂ : SatisfiesHomogeneousBoundaryODE σ μ γ φ₂ η₂) (h : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φ₁ η₁ x = gittinsAnalyticFormula σ h φ₂ η₂ x := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode₁ with
    ⟨hφ1, hη1, hLφ1, hLη1, -, hφ1_top, hη1_bot⟩
  obtain ⟨c₁, hc₁⟩ := eq_const_mul_left_of_tendsto_atTop hσ hγ hμ hode₂ hφ1 hLφ1 hφ1_top
  obtain ⟨c₂, hc₂⟩ := eq_const_mul_right_of_tendsto_atBot hσ hγ hμ hode₂ hη1 hLη1 hη1_bot
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hode₁.left_ne_zero hγ 0 (by rw [hc₁ 0, h0, zero_mul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hode₁.right_ne_zero hγ 0 (by rw [hc₂ 0, h0, zero_mul])
  rw [show φ₁ = c₁ • φ₂ from funext hc₁, show η₁ = c₂ • η₂ from funext hc₂]
  exact gittinsAnalyticFormula_smul σ h φ₂ η₂ hc₁_ne hc₂_ne x

/-- Analytic measure-change Gittins representation: for any $\sigma, \Gamma, \alpha > 0$,
continuous $\mu$, positive Doob harmonic function $F$ of $\mathcal{L}_\Gamma$, homogeneous boundary
ODE pair $(\varphi_{\alpha, \Gamma}, \eta_{\alpha, \Gamma})$ of $\mathcal{L}_{\alpha, \Gamma}$, and
homogeneous boundary ODE pair $(\varphi_{\alpha + \Gamma}, \eta_{\alpha + \Gamma})$ of
$\mathcal{L}_{\alpha + \Gamma}$, `gittinsAnalyticFormula` for $(\varphi_{\alpha, \Gamma},
\eta_{\alpha, \Gamma})$ equals `doobGittinsFormula` for $(\varphi_{\alpha + \Gamma},
\eta_{\alpha + \Gamma}, F)$ without any drift-growth restrictions. -/
theorem gittinsAnalyticFormula_eq_doobGittinsFormula {σ : ℝ} {μ : ℝ → ℝ} {Γ α : ℝ}
    {F φαΓ ηαΓ φ_sum η_sum : ℝ → ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) (hα : 0 < α)
    (hμ : Continuous μ) (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hode_mod : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ μ F) α φαΓ ηαΓ)
    (hode_sum : SatisfiesHomogeneousBoundaryODE σ μ (α + Γ) φ_sum η_sum)
    (h : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φαΓ ηαΓ x = doobGittinsFormula σ h φ_sum η_sum F x := by
  have hode_prod := satisfiesHomogeneousBoundaryODE_mul_doob hΓ hα hF hode_mod
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode_prod with
    ⟨hp1, hp2, hLp1, hLp2, -, hp_top, hp_bot⟩
  have hsum_pos : 0 < α + Γ := by linarith
  obtain ⟨c₁, hc₁⟩ := eq_const_mul_left_of_tendsto_atTop hσ hsum_pos hμ hode_sum hp1 hLp1 hp_top
  obtain ⟨c₂, hc₂⟩ := eq_const_mul_right_of_tendsto_atBot hσ hsum_pos hμ hode_sum hp2 hLp2 hp_bot
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hode_prod.left_ne_zero hsum_pos 0 (by rw [hc₁ 0, h0, zero_mul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hode_prod.right_ne_zero hsum_pos 0 (by rw [hc₂ 0, h0, zero_mul])
  have hφ_eq : φαΓ = fun y ↦ (c₁ • φ_sum) y / F y := funext fun y ↦ by
    dsimp [Pi.smul_apply]; rw [← hc₁ y, mul_div_cancel_left₀ _ (hF.ne_zero y)]
  have hη_eq : ηαΓ = fun y ↦ (c₂ • η_sum) y / F y := funext fun y ↦ by
    dsimp [Pi.smul_apply]; rw [← hc₂ y, mul_div_cancel_left₀ _ (hF.ne_zero y)]
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hode_sum with ⟨hs1, hs2, -, -, -, -, -⟩
  have hdφ : Differentiable ℝ (c₁ • φ_sum) :=
    ((contDiff_const (c := c₁)).mul hs1).differentiable two_ne_zero
  have hdη : Differentiable ℝ (c₂ • η_sum) :=
    ((contDiff_const (c := c₂)).mul hs2).differentiable two_ne_zero
  rw [hφ_eq, hη_eq, gittinsAnalyticFormula_doob_eq σ h hdφ hdη hF.differentiable hF.ne_zero x,
    doobGittinsFormula_smul σ h φ_sum η_sum F hc₁_ne hc₂_ne x]

/-! ### 4. Closed-form analytic Gittins indices for drifted Brownian and DMPS diffusions -/

private lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ Real.exp (-r * x)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ -r * x) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop' hr)
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_exp_pos_mul_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ Real.exp (r * x)) atBot (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_exp_neg_mul_atTop hr).comp tendsto_neg_atBot_atTop

private lemma deriv_exp_const_mul (c : ℝ) :
    deriv (fun x : ℝ ↦ Real.exp (c * x)) = fun x ↦ c * Real.exp (c * x) := by
  ext x
  have h : HasDerivAt (fun y ↦ Real.exp (c * y)) (Real.exp (c * x) * (c * 1)) x :=
    ((hasDerivAt_id x).const_mul c).exp
  simpa [mul_comm] using h.deriv

private lemma deriv_deriv_exp_const_mul (c : ℝ) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.exp (c * y))) x = c ^ 2 * Real.exp (c * x) := by
  rw [deriv_exp_const_mul c, deriv_const_mul_field c, deriv_exp_const_mul c]; ring

private lemma wronskian_exp_neg_pos (r x : ℝ) :
    wronskian (fun y ↦ Real.exp (-r * y)) (fun y ↦ Real.exp (r * y)) x = 2 * r := by
  rw [wronskian_apply, congrFun (deriv_exp_const_mul (-r)) x, congrFun (deriv_exp_const_mul r) x]
  have hexp : Real.exp (-r * x) * Real.exp (r * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination 2 * r * hexp

/-- Pure Brownian homogeneous boundary ODE pair $(\exp(-\frac{\sqrt{2\gamma}}{\sigma} x),
\exp(\frac{\sqrt{2\gamma}}{\sigma} x))$ for $\mathcal{L}_\gamma = \frac{\sigma^2}{2}\partial_{xx}
- \gamma$. -/
theorem bm_satisfiesHomogeneousBoundaryODE_of_pos {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    SatisfiesHomogeneousBoundaryODE σ 0 γ
      (fun x ↦ Real.exp (-(Real.sqrt (2 * γ) / σ) * x))
      (fun x ↦ Real.exp ((Real.sqrt (2 * γ) / σ) * x)) := by
  set r : ℝ := Real.sqrt (2 * γ) / σ
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  have hr_sq : r ^ 2 = 2 * γ / σ ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [satisfiesHomogeneousBoundaryODE_iff]
  refine ⟨(contDiff_const.mul contDiff_id).exp, (contDiff_const.mul contDiff_id).exp,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, tendsto_exp_neg_mul_atTop hr,
    tendsto_exp_pos_mul_atBot hr⟩
  · rw [discountedGenerator_apply, deriv_deriv_exp_const_mul (-r) x,
      congrFun (deriv_exp_const_mul (-r)) x, Pi.zero_apply, zero_mul, add_zero, neg_sq, hr_sq]
    field_simp [hσ2]; ring
  · rw [discountedGenerator_apply, deriv_deriv_exp_const_mul r x,
      congrFun (deriv_exp_const_mul r) x, Pi.zero_apply, zero_mul, add_zero, hr_sq]
    field_simp [hσ2]; ring
  · rw [wronskian_exp_neg_pos r x]; positivity

private lemma integral_Ioi_mul_exp_neg_sub {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ) (x : ℝ) :
    ∫ s in Ioi x, h s * Real.exp (-c * (s - x)) =
      (1 / c) * ∫ z in Ioi (0 : ℝ), h (x + z / c) * Real.exp (-z) := by
  let Φ : ℝ → ℝ := fun z ↦ x + z / c
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt Φ (1 / c) (Ioi (0 : ℝ)) z := by
    intro z _
    have hd : HasDerivAt Φ (0 + 1 / c) z :=
      (hasDerivAt_const z x).add ((hasDerivAt_id z).div_const c)
    rw [zero_add] at hd; exact hd.hasDerivWithinAt
  have hinj : InjOn Φ (Ioi (0 : ℝ)) := fun z₁ _ z₂ _ heq ↦
    (div_left_inj₀ hc.ne').mp (by dsimp [Φ] at heq; linarith)
  have himg : Φ '' Ioi (0 : ℝ) = Ioi x := by
    ext s; simp only [mem_image, mem_Ioi, Φ]
    exact ⟨fun ⟨z, hz, hs⟩ ↦ by linarith [div_pos hz hc],
      fun hs ↦ ⟨c * (s - x), mul_pos hc (sub_pos.mpr hs),
        by rw [mul_div_cancel_left₀ _ hc.ne']; ring⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have habs : |1 / c| = 1 / c := abs_of_pos (one_div_pos.mpr hc)
  have hcongr : ∀ z : ℝ, |1 / c| • (h (Φ z) * Real.exp (-c * (Φ z - x))) =
      (1 / c) * (h (x + z / c) * Real.exp (-z)) := fun z ↦ by
    rw [habs, smul_eq_mul]; congr 2; dsimp [Φ]
    rw [show x + z / c - x = z / c by ring, neg_mul, mul_div_cancel₀ _ hc.ne']
  simp_rw [hcongr]
  exact integral_const_mul (1 / c) _

private lemma integrableOn_mul_exp_neg_sub {h : ℝ → ℝ} {α k K c : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hc : 0 < c) (x : ℝ) :
    IntegrableOn (fun s ↦ h s * Real.exp (-c * (s - x))) (Ioi x) := by
  let M : ℝ := max |α * k| |α * K|
  have hexp_int : IntegrableOn (fun s ↦ (M * Real.exp (c * x)) * Real.exp (-c * s)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) x).const_mul (M * Real.exp (c * x))
  have hcont : Continuous (fun s ↦ h s * Real.exp (-c * (s - x))) :=
    hadm.continuous.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  refine hexp_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show Real.exp (-c * (s - x)) = Real.exp (c * x) * Real.exp (-c * s) by
      rw [← Real.exp_add]; ring_nf]
  calc
    |h s| * (Real.exp (c * x) * Real.exp (-c * s))
        ≤ M * (Real.exp (c * x) * Real.exp (-c * s)) :=
          mul_le_mul_of_nonneg_right (hadm.abs_le s) (by positivity)
    _ = M * Real.exp (c * x) * Real.exp (-c * s) := by ring

/-! #### Drifted Brownian motion -/

/-- Strict positivity $\beta > 0$ of the drifted Brownian decay rate
`driftedBmRateBeta μ₀ σ α` for every $\mu_0 \in \mathbb{R}$, $\sigma > 0$, and $\alpha > 0$. -/
theorem driftedBmRateBeta_pos (μ₀ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    0 < driftedBmRateBeta μ₀ σ α := by
  rw [driftedBmRateBeta_apply]
  have hpos : 0 < 2 * α * σ ^ 2 := by positivity
  have hlt : μ₀ < Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2) :=
    (le_abs_self μ₀).trans_lt ((Real.sqrt_sq_eq_abs μ₀).symm ▸
      Real.sqrt_lt_sqrt (sq_nonneg μ₀) (by linarith))
  exact div_pos (sub_pos.mpr hlt) (sq_pos_of_pos hσ)

/-- Companion positive exponential spatial rate
$\frac{\sqrt{\mu_0^2 + 2\alpha\sigma^2} + \mu_0}{\sigma^2}$ for the decreasing homogeneous
solution of drifted Brownian motion. -/
noncomputable def driftedBmRateAlpha (μ₀ σ α : ℝ) : ℝ :=
  (Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2) + μ₀) / σ ^ 2

@[simp, grind =]
theorem driftedBmRateAlpha_apply (μ₀ σ α : ℝ) :
    driftedBmRateAlpha μ₀ σ α = (Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2) + μ₀) / σ ^ 2 := rfl

theorem driftedBmRateAlpha_pos (μ₀ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    0 < driftedBmRateAlpha μ₀ σ α := by
  rw [driftedBmRateAlpha_apply]
  have hpos : 0 < 2 * α * σ ^ 2 := by positivity
  have hlt : -μ₀ < Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2) :=
    (neg_le_abs μ₀).trans_lt ((Real.sqrt_sq_eq_abs μ₀).symm ▸
      Real.sqrt_lt_sqrt (sq_nonneg μ₀) (by linarith))
  exact div_pos (by linarith) (sq_pos_of_pos hσ)

/-- Decreasing exponential homogeneous solution $\varphi_{\mathrm{drift}}(x) =
\exp(-\alpha_- x)$ of drifted Brownian motion. -/
noncomputable def driftedBmPhi (μ₀ σ α x : ℝ) : ℝ := Real.exp (-driftedBmRateAlpha μ₀ σ α * x)

theorem driftedBmPhi_def (μ₀ σ α : ℝ) :
    driftedBmPhi μ₀ σ α = fun x ↦ Real.exp (-driftedBmRateAlpha μ₀ σ α * x) := rfl

@[simp, grind =]
theorem driftedBmPhi_apply (μ₀ σ α x : ℝ) :
    driftedBmPhi μ₀ σ α x = Real.exp (-driftedBmRateAlpha μ₀ σ α * x) := rfl

/-- Increasing exponential homogeneous solution $\eta_{\mathrm{drift}}(x) = \exp(\beta x)$ of
drifted Brownian motion. -/
noncomputable def driftedBmEta (μ₀ σ α x : ℝ) : ℝ := Real.exp (driftedBmRateBeta μ₀ σ α * x)

theorem driftedBmEta_def (μ₀ σ α : ℝ) :
    driftedBmEta μ₀ σ α = fun x ↦ Real.exp (driftedBmRateBeta μ₀ σ α * x) := rfl

@[simp, grind =]
theorem driftedBmEta_apply (μ₀ σ α x : ℝ) :
    driftedBmEta μ₀ σ α x = Real.exp (driftedBmRateBeta μ₀ σ α * x) := rfl

/-- Every constant drift $x \mapsto \mu_0$ satisfies the Karatzas drift-derivative condition with
$\alpha_0 = \beta = \alpha > 0$. -/
theorem driftedBm_satisfiesKaratzasDriftCondition (μ₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    SatisfiesKaratzasDriftCondition (fun _ ↦ μ₀) α α α := by
  rw [satisfiesKaratzasDriftCondition_iff]
  exact ⟨hα, hα, fun _ ↦ by rw [deriv_const]; exact ⟨by linarith, by linarith⟩⟩

/-- Explicit exponential homogeneous boundary ODE solution pair for drifted Brownian motion
$\mathrm{d}X_t = \mu_0\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$. -/
theorem driftedBm_satisfiesHomogeneousBoundaryODE (μ₀ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    SatisfiesHomogeneousBoundaryODE σ (fun _ ↦ μ₀) α
      (driftedBmPhi μ₀ σ α) (driftedBmEta μ₀ σ α) := by
  let r₁ : ℝ := driftedBmRateAlpha μ₀ σ α
  let r₂ : ℝ := driftedBmRateBeta μ₀ σ α
  let S : ℝ := Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2)
  have hr₁ : 0 < r₁ := driftedBmRateAlpha_pos μ₀ hσ hα
  have hr₂ : 0 < r₂ := driftedBmRateBeta_pos μ₀ hσ hα
  have hS_sq : S ^ 2 = μ₀ ^ 2 + 2 * α * σ ^ 2 := Real.sq_sqrt (by positivity)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [satisfiesHomogeneousBoundaryODE_iff, driftedBmPhi_def, driftedBmEta_def]
  refine ⟨(contDiff_const.mul contDiff_id).exp, (contDiff_const.mul contDiff_id).exp,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, tendsto_exp_neg_mul_atTop hr₁,
    tendsto_exp_pos_mul_atBot hr₂⟩
  · rw [discountedGenerator_apply, deriv_deriv_exp_const_mul (-r₁) x,
      congrFun (deriv_exp_const_mul (-r₁)) x]
    have hr₁_eq : σ ^ 2 * r₁ = S + μ₀ := by
      change σ ^ 2 * driftedBmRateAlpha μ₀ σ α = S + μ₀
      rw [driftedBmRateAlpha_apply, mul_div_cancel₀ _ hσ2]
    have h2 : 2 * σ ^ 2 * ((σ ^ 2 / 2) * (-r₁) ^ 2 + μ₀ * (-r₁) - α) = 0 := by
      rw [show 2 * σ ^ 2 * ((σ ^ 2 / 2) * (-r₁) ^ 2 + μ₀ * (-r₁) - α) =
          (σ ^ 2 * r₁) ^ 2 - 2 * μ₀ * (σ ^ 2 * r₁) - 2 * α * σ ^ 2 by ring, hr₁_eq]
      linear_combination hS_sq
    linear_combination Real.exp (-r₁ * x) * ((mul_eq_zero.mp h2).resolve_left (by positivity))
  · rw [discountedGenerator_apply, deriv_deriv_exp_const_mul r₂ x,
      congrFun (deriv_exp_const_mul r₂) x]
    have hr₂_eq : σ ^ 2 * r₂ = S - μ₀ := by
      change σ ^ 2 * driftedBmRateBeta μ₀ σ α = S - μ₀
      rw [driftedBmRateBeta_apply, mul_div_cancel₀ _ hσ2]
    have h2 : 2 * σ ^ 2 * ((σ ^ 2 / 2) * r₂ ^ 2 + μ₀ * r₂ - α) = 0 := by
      rw [show 2 * σ ^ 2 * ((σ ^ 2 / 2) * r₂ ^ 2 + μ₀ * r₂ - α) =
          (σ ^ 2 * r₂) ^ 2 + 2 * μ₀ * (σ ^ 2 * r₂) - 2 * α * σ ^ 2 by ring, hr₂_eq]
      linear_combination hS_sq
    linear_combination Real.exp (r₂ * x) * ((mul_eq_zero.mp h2).resolve_left (by positivity))
  · rw [wronskian_apply, congrFun (deriv_exp_const_mul (-r₁)) x,
      congrFun (deriv_exp_const_mul r₂) x]
    have hexp_eq : Real.exp (-r₁ * x) * Real.exp (r₂ * x) = Real.exp ((r₂ - r₁) * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [show Real.exp (-r₁ * x) * (r₂ * Real.exp (r₂ * x)) -
        -r₁ * Real.exp (-r₁ * x) * Real.exp (r₂ * x) =
        (r₁ + r₂) * Real.exp ((r₂ - r₁) * x) by rw [← hexp_eq]; ring]
    exact mul_ne_zero (by positivity) (Real.exp_ne_zero _)

private lemma driftedBm_doob_ne_zero {σ α μ₀ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ₀ : μ₀ ≠ 0)
    {φ_drift η_drift : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ (fun _ ↦ μ₀) α φ_drift η_drift)
    (h : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φ_drift η_drift x = driftedBmGittinsFormula μ₀ σ α h x := by
  let Γ : ℝ := μ₀ ^ 2 / (2 * σ ^ 2)
  have hΓ : 0 < Γ := div_pos (sq_pos_of_ne_zero hμ₀) (by positivity)
  let A : ℝ := Real.sqrt (2 * Γ) / σ
  let B : ℝ := Real.sqrt (2 * (α + Γ)) / σ
  let r₀ : ℝ := μ₀ / σ ^ 2
  have hA_eq : A = |μ₀| / σ ^ 2 := by
    dsimp [A, Γ]
    have h1 : 2 * (μ₀ ^ 2 / (2 * σ ^ 2)) = (|μ₀| / σ) ^ 2 := by
      rw [div_pow, sq_abs]; field_simp [hσ.ne']
    rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hσ.le), div_div, ← sq]
  have hB_eq : B = Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2) / σ ^ 2 := by
    dsimp [B, Γ]
    have h1 : 2 * (α + μ₀ ^ 2 / (2 * σ ^ 2)) = (μ₀ ^ 2 + 2 * α * σ ^ 2) / σ ^ 2 := by
      field_simp [hσ.ne']; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le, div_div, ← sq]
  have hBr_beta : B - r₀ = driftedBmRateBeta μ₀ σ α := by
    rw [hB_eq, driftedBmRateBeta_apply]; dsimp [r₀]; ring
  have hBr_alpha : B + r₀ = driftedBmRateAlpha μ₀ σ α := by
    rw [hB_eq, driftedBmRateAlpha_apply]; dsimp [r₀]; ring
  have hBr_sub_pos : 0 < B - r₀ := hBr_beta ▸ driftedBmRateBeta_pos μ₀ hσ hα
  have hBr_add_pos : 0 < B + r₀ := hBr_alpha ▸ driftedBmRateAlpha_pos μ₀ hσ hα
  have hB_pos : 0 < B := by linarith
  let F : ℝ → ℝ := fun y ↦ Real.exp (r₀ * y)
  have hF_harm : IsPositiveDoobHarmonic σ 0 Γ F := by
    rcases lt_or_gt_of_ne hμ₀ with hneg | hpos
    · have hrA : r₀ = -A := by rw [hA_eq, abs_of_neg hneg]; dsimp [r₀]; ring
      exact ⟨1, 0, fun y ↦ Real.exp (-A * y), fun y ↦ Real.exp (A * y),
        bm_satisfiesHomogeneousBoundaryODE_of_pos hσ hΓ,
        fun y ↦ by dsimp [F]; rw [hrA]; ring, fun _ ↦ Real.exp_pos _⟩
    · have hrA : r₀ = A := by rw [hA_eq, abs_of_pos hpos]
      exact ⟨0, 1, fun y ↦ Real.exp (-A * y), fun y ↦ Real.exp (A * y),
        bm_satisfiesHomogeneousBoundaryODE_of_pos hσ hΓ,
        fun y ↦ by dsimp [F]; rw [hrA]; ring, fun _ ↦ Real.exp_pos _⟩
  have hm_eq : doobModifiedDrift σ 0 F = fun _ ↦ μ₀ := by
    ext y; rw [hF_harm.doobModifiedDrift_eq y, Pi.zero_apply, zero_add]; dsimp [F, r₀]
    rw [congrFun (deriv_exp_const_mul (μ₀ / σ ^ 2)) y,
      mul_div_cancel_right₀ _ (Real.exp_ne_zero _), mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
  have hode_mod : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ 0 F) α
      φ_drift η_drift := by rwa [hm_eq]
  have hode_sum := bm_satisfiesHomogeneousBoundaryODE_of_pos hσ (by linarith : 0 < α + Γ)
  rw [gittinsAnalyticFormula_eq_doobGittinsFormula hσ hΓ hα continuous_const hF_harm
    hode_mod hode_sum h x, doobGittinsFormula_apply]
  change (wronskian (fun y ↦ Real.exp (-B * y)) (fun y ↦ Real.exp (B * y)) x /
      wronskian (fun y ↦ Real.exp (-B * y)) F x) *
      ∫ s in Ioi x, (2 * h s * Real.exp (-B * s) * F s) /
        (σ ^ 2 * wronskian (fun y ↦ Real.exp (-B * y)) (fun y ↦ Real.exp (B * y)) s) =
    driftedBmGittinsFormula μ₀ σ α h x
  have hw_F : wronskian (fun y ↦ Real.exp (-B * y)) F x =
      (B + r₀) * Real.exp (-(B - r₀) * x) := by
    dsimp [F]; rw [wronskian_apply, congrFun (deriv_exp_const_mul (-B)) x,
      congrFun (deriv_exp_const_mul r₀) x]
    have hexp : Real.exp (-B * x) * Real.exp (r₀ * x) = Real.exp (-(B - r₀) * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [← hexp]; ring
  simp_rw [wronskian_exp_neg_pos B]; rw [hw_F]
  have hint_eq : (fun s ↦ (2 * h s * Real.exp (-B * s) * F s) / (σ ^ 2 * (2 * B))) =
      fun s ↦ (1 / (σ ^ 2 * B) * Real.exp (-(B - r₀) * x)) *
        (h s * Real.exp (-(B - r₀) * (s - x))) := by
    ext s; dsimp [F]
    have hexp : Real.exp (-B * s) * Real.exp (r₀ * s) =
        Real.exp (-(B - r₀) * x) * Real.exp (-(B - r₀) * (s - x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc
      (2 * h s * Real.exp (-B * s) * Real.exp (r₀ * s)) / (σ ^ 2 * (2 * B))
          = (2 * (h s * (Real.exp (-B * s) * Real.exp (r₀ * s)))) / (2 * (σ ^ 2 * B)) := by ring
      _ = (h s * (Real.exp (-B * s) * Real.exp (r₀ * s))) / (σ ^ 2 * B) :=
          mul_div_mul_left _ _ two_ne_zero
      _ = (1 / (σ ^ 2 * B) * Real.exp (-(B - r₀) * x)) *
            (h s * Real.exp (-(B - r₀) * (s - x))) := by rw [hexp]; ring
  rw [hint_eq, integral_const_mul, integral_Ioi_mul_exp_neg_sub hBr_sub_pos h x, hBr_beta,
    driftedBmGittinsFormula_apply, ← mul_assoc, ← mul_assoc]
  congr 1
  have hprod_Br : σ ^ 2 * (B + r₀) * driftedBmRateBeta μ₀ σ α = 2 * α := by
    let S : ℝ := Real.sqrt (μ₀ ^ 2 + 2 * α * σ ^ 2)
    have hS_sq : S ^ 2 = μ₀ ^ 2 + 2 * α * σ ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : σ ^ 2 * (B + r₀) = S + μ₀ := by
      rw [hBr_alpha, driftedBmRateAlpha_apply, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
    have h2 : driftedBmRateBeta μ₀ σ α = (S - μ₀) / σ ^ 2 := driftedBmRateBeta_apply μ₀ σ α
    rw [h1, h2, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hσ.ne')]
    linear_combination hS_sq
  have hexp_ne : Real.exp (-(B - r₀) * x) ≠ 0 := Real.exp_ne_zero _
  have hbeta_ne : driftedBmRateBeta μ₀ σ α ≠ 0 := (driftedBmRateBeta_pos μ₀ hσ hα).ne'
  field_simp [hBr_add_pos.ne', hexp_ne, hσ.ne', hB_pos.ne', hbeta_ne, hα.ne']
  linear_combination -hprod_Br

private lemma driftedBm_zero_case {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {φ_drift η_drift : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ (fun _ ↦ (0 : ℝ)) α φ_drift η_drift)
    (h : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φ_drift η_drift x = driftedBmGittinsFormula 0 σ α h x := by
  have hbm := bm_satisfiesHomogeneousBoundaryODE_of_pos hσ hα
  rw [gittinsAnalyticFormula_congr_ode hσ hα continuous_const hode hbm h x,
    gittinsAnalyticFormula_apply, resolventIntegralUpper_apply]
  set r : ℝ := Real.sqrt (2 * α) / σ
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  have hr_beta : r = driftedBmRateBeta 0 σ α := by
    rw [driftedBmRateBeta_apply]
    have hsqrt : Real.sqrt (0 ^ 2 + 2 * α * σ ^ 2) = Real.sqrt (2 * α) * σ := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    rw [hsqrt, sub_zero]; dsimp [r]; field_simp [hσ.ne']
  have hw1 : wronskian (fun y ↦ Real.exp (-r * y)) (fun _ ↦ 1) x = r * Real.exp (-r * x) := by
    rw [wronskian_one_right, congrFun (deriv_exp_const_mul (-r)) x]; ring
  simp_rw [wronskian_exp_neg_pos r]; rw [hw1]
  have hint_eq : (fun s ↦ (2 * h s * Real.exp (-r * s)) / (σ ^ 2 * (2 * r))) =
      fun s ↦ (1 / (σ ^ 2 * r) * Real.exp (-r * x)) * (h s * Real.exp (-r * (s - x))) := by
    ext s
    have hexp : Real.exp (-r * s) = Real.exp (-r * x) * Real.exp (-r * (s - x)) := by
      rw [← Real.exp_add]; ring_nf
    calc
      (2 * h s * Real.exp (-r * s)) / (σ ^ 2 * (2 * r))
          = (2 * (h s * Real.exp (-r * s))) / (2 * (σ ^ 2 * r)) := by ring
      _ = (h s * Real.exp (-r * s)) / (σ ^ 2 * r) := mul_div_mul_left _ _ two_ne_zero
      _ = (1 / (σ ^ 2 * r) * Real.exp (-r * x)) * (h s * Real.exp (-r * (s - x))) := by
          rw [hexp]; ring
  rw [hint_eq, integral_const_mul, integral_Ioi_mul_exp_neg_sub hr h x, hr_beta,
    driftedBmGittinsFormula_apply, ← mul_assoc, ← mul_assoc]
  congr 1
  have hr_sq : σ ^ 2 * driftedBmRateBeta 0 σ α ^ 2 = 2 * α := by
    rw [← hr_beta]; dsimp [r]
    rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
  have hbeta_ne : driftedBmRateBeta 0 σ α ≠ 0 := hr_beta ▸ hr.ne'
  field_simp [hbeta_ne, Real.exp_ne_zero (-driftedBmRateBeta 0 σ α * x), hσ.ne', hα.ne']
  linear_combination -hr_sq

/-- Analytic closed-form Gittins index of drifted Brownian motion derived via Doob measure change:
for every admissible reward structure $(h, \alpha, k, K)$, real drift $\mu_0 \in \mathbb{R}$,
volatility $\sigma > 0$, and homogeneous boundary ODE pair $(\varphi_{\mathrm{drift}},
\eta_{\mathrm{drift}})$, `gittinsAnalyticFormula` coincides with `driftedBmGittinsFormula`. -/
theorem driftedBm_analytic_gittins {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {φ_drift η_drift : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ (fun _ ↦ μ₀) α φ_drift η_drift) (x : ℝ) :
    gittinsAnalyticFormula σ h φ_drift η_drift x = driftedBmGittinsFormula μ₀ σ α h x := by
  by_cases hμ₀ : μ₀ = 0
  · subst hμ₀; exact driftedBm_zero_case hσ hadm.1 hode h x
  · exact driftedBm_doob_ne_zero hσ hadm.1 hμ₀ hode h x

/-- Specialization of `driftedBm_analytic_gittins` to the canonical exponential pair
`(driftedBmPhi μ₀ σ α, driftedBmEta μ₀ σ α)`. -/
theorem driftedBm_analytic_gittins_explicit {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gittinsAnalyticFormula σ h (driftedBmPhi μ₀ σ α) (driftedBmEta μ₀ σ α) x =
      driftedBmGittinsFormula μ₀ σ α h x :=
  driftedBm_analytic_gittins hadm μ₀ hσ (driftedBm_satisfiesHomogeneousBoundaryODE μ₀ hσ hadm.1) x

/-- At zero drift $\mu_0 = 0$, `driftedBmGittinsFormula` reduces to `bmGittinsFormula`. -/
theorem driftedBmGittinsFormula_zero_eq_bmGittinsFormula {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : ℝ → ℝ) (x : ℝ) :
    driftedBmGittinsFormula 0 σ α h x = bmGittinsFormula σ α h x := by
  rw [driftedBmGittinsFormula_apply, bmGittinsFormula_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  congr 2
  rw [driftedBmRateBeta_apply]
  have hsqrt : Real.sqrt (0 ^ 2 + 2 * α * σ ^ 2) = Real.sqrt (2 * α) * σ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt, sub_zero]
  have hsqrt_ne : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', hsqrt_ne]

/-! #### Dynamic mean-preserving spread (DMPS) diffusion -/

private lemma hasDerivAt_cosh_const_mul (c x : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (c * y)) (c * Real.sinh (c * x)) x := by
  have h : HasDerivAt (fun y ↦ Real.cosh (c * y)) (Real.sinh (c * x) * (c * 1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_cosh (c * x)) ((hasDerivAt_id x).const_mul c)
  simpa [mul_comm] using h

/-- Symmetric hyperbolic-cosine Doob harmonic function $F_\Gamma(x) = \cosh(A x)$ generating the
DMPS drift from driftless Brownian motion with equal weights $p = q = \frac{1}{2}$. -/
noncomputable def dmpsDoobF (σ Γ x : ℝ) : ℝ := Real.cosh (dmpsRateA σ Γ * x)

theorem dmpsDoobF_def (σ Γ : ℝ) : dmpsDoobF σ Γ = fun x ↦ Real.cosh (dmpsRateA σ Γ * x) := rfl

@[simp, grind =]
theorem dmpsDoobF_apply (σ Γ x : ℝ) : dmpsDoobF σ Γ x = Real.cosh (dmpsRateA σ Γ * x) := rfl

/-- Decreasing Brownian homogeneous solution $\varphi_{\alpha + \Gamma}(x) = e^{-B x}$ at combined
rate $B = \frac{\sqrt{2(\alpha + \Gamma)}}{\sigma}$. -/
noncomputable def dmpsSumPhi (σ α Γ x : ℝ) : ℝ := Real.exp (-dmpsRateB σ α Γ * x)

theorem dmpsSumPhi_def (σ α Γ : ℝ) :
    dmpsSumPhi σ α Γ = fun x ↦ Real.exp (-dmpsRateB σ α Γ * x) := rfl

@[simp, grind =]
theorem dmpsSumPhi_apply (σ α Γ x : ℝ) :
    dmpsSumPhi σ α Γ x = Real.exp (-dmpsRateB σ α Γ * x) := rfl

/-- Increasing Brownian homogeneous solution $\eta_{\alpha + \Gamma}(x) = e^{B x}$ at combined
rate $B = \frac{\sqrt{2(\alpha + \Gamma)}}{\sigma}$. -/
noncomputable def dmpsSumEta (σ α Γ x : ℝ) : ℝ := Real.exp (dmpsRateB σ α Γ * x)

theorem dmpsSumEta_def (σ α Γ : ℝ) :
    dmpsSumEta σ α Γ = fun x ↦ Real.exp (dmpsRateB σ α Γ * x) := rfl

@[simp, grind =]
theorem dmpsSumEta_apply (σ α Γ x : ℝ) :
    dmpsSumEta σ α Γ x = Real.exp (dmpsRateB σ α Γ * x) := rfl

/-- `dmpsDoobF σ Γ` is a strictly positive Doob $\Gamma$-harmonic function for driftless Brownian
motion (`p = 1 / 2`, `q = 1 / 2`). -/
theorem dmps_isPositiveDoobHarmonic {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) :
    IsPositiveDoobHarmonic σ 0 Γ (dmpsDoobF σ Γ) := by
  refine ⟨1 / 2, 1 / 2, fun x ↦ Real.exp (-(Real.sqrt (2 * Γ) / σ) * x),
    fun x ↦ Real.exp ((Real.sqrt (2 * Γ) / σ) * x), bm_satisfiesHomogeneousBoundaryODE_of_pos hσ hΓ,
    fun x ↦ ?_, fun _ ↦ Real.cosh_pos _⟩
  rw [dmpsDoobF_apply, dmpsRateA_apply, Real.cosh_eq]; ring_nf

/-- Applying `doobModifiedDrift` to `dmpsDoobF σ Γ` on driftless Brownian motion yields the
hyperbolic-tangent DMPS drift $m(x) = \sigma^2 A \tanh(A x)$. -/
theorem doobModifiedDrift_dmpsDoobF {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) :
    doobModifiedDrift σ 0 (dmpsDoobF σ Γ) = dmpsDrift σ Γ := by
  ext x
  rw [(dmps_isPositiveDoobHarmonic hσ hΓ).doobModifiedDrift_eq x, Pi.zero_apply, zero_add,
    dmpsDrift_apply]
  have hd : HasDerivAt (dmpsDoobF σ Γ) (dmpsRateA σ Γ * Real.sinh (dmpsRateA σ Γ * x)) x := by
    rw [dmpsDoobF_def]; exact hasDerivAt_cosh_const_mul (dmpsRateA σ Γ) x
  rw [hd.deriv, dmpsDoobF_apply, mul_div_assoc, ← Real.tanh_eq_sinh_div_cosh, mul_assoc]

/-- Exact spatial derivative $m'(x) = 2\Gamma \mathrm{sech}^2(A x)$ of `dmpsDrift σ Γ`. -/
theorem deriv_dmpsDrift {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) (x : ℝ) :
    deriv (dmpsDrift σ Γ) x = 2 * Γ * ((Real.cosh (dmpsRateA σ Γ * x)) ^ 2)⁻¹ := by
  let A : ℝ := dmpsRateA σ Γ
  have hcosh_pos : 0 < Real.cosh (A * x) := Real.cosh_pos (A * x)
  have htanh : HasDerivAt Real.tanh ((Real.cosh (A * x)) ^ 2)⁻¹ (A * x) := by
    convert (Real.hasDerivAt_sinh (A * x)).div (Real.hasDerivAt_cosh (A * x)) hcosh_pos.ne' using 1
    · ext y; exact Real.tanh_eq_sinh_div_cosh y
    · have hsq := Real.cosh_sq_sub_sinh_sq (A * x); field_simp [hcosh_pos.ne']; linarith
  have hcomp : HasDerivAt (fun y ↦ Real.tanh (A * y)) (((Real.cosh (A * x)) ^ 2)⁻¹ * A) x :=
    HasDerivAt.comp x htanh (by simpa using (hasDerivAt_id x).const_mul A)
  have hd : HasDerivAt (dmpsDrift σ Γ) (σ ^ 2 * A * (((Real.cosh (A * x)) ^ 2)⁻¹ * A)) x := by
    rw [dmpsDrift_def]; exact hcomp.const_mul (σ ^ 2 * A)
  have hσA2 : σ ^ 2 * A ^ 2 = 2 * Γ := by
    change σ ^ 2 * (dmpsRateA σ Γ) ^ 2 = 2 * Γ
    rw [dmpsRateA_apply, div_pow, Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
  rw [hd.deriv]; linear_combination ((Real.cosh (A * x)) ^ 2)⁻¹ * hσA2

/-- When $0 < \Gamma < \alpha / 2$ and $\sigma > 0$, `dmpsDrift σ Γ` satisfies the strict Karatzas
drift-derivative condition with lower bound $\alpha_0 = \frac{\alpha - 2\Gamma}{2}$ and upper bound
$b = \alpha + 1$. -/
theorem dmps_satisfiesStrictKaratzasCondition {σ Γ α : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ)
    (hΓα : Γ < α / 2) :
    SatisfiesStrictKaratzasCondition (dmpsDrift σ Γ) α ((α - 2 * Γ) / 2) (α + 1) := by
  rw [satisfiesStrictKaratzasCondition_iff]
  refine ⟨by linarith, by linarith, fun x ↦ ?_⟩
  rw [deriv_dmpsDrift hσ hΓ x]
  let c : ℝ := ((Real.cosh (dmpsRateA σ Γ * x)) ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _))
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))
  have hd_pos : 0 < 2 * Γ * c := mul_pos (by positivity) hc_pos
  have hd_le : 2 * Γ * c ≤ 2 * Γ := mul_le_of_le_one_right (by positivity) hc_le
  exact ⟨by linarith, by linarith⟩

/-- `(dmpsSumPhi σ α Γ, dmpsSumEta σ α Γ)` solves the driftless Brownian homogeneous boundary ODE
at combined discount $\alpha + \Gamma$. -/
theorem dmpsSum_satisfiesHomogeneousBoundaryODE {σ α Γ : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hΓ : 0 < Γ) :
    SatisfiesHomogeneousBoundaryODE σ 0 (α + Γ) (dmpsSumPhi σ α Γ) (dmpsSumEta σ α Γ) := by
  rw [dmpsSumPhi_def, dmpsSumEta_def]
  simpa [dmpsRateB_apply] using
    bm_satisfiesHomogeneousBoundaryODE_of_pos hσ (by linarith : 0 < α + Γ)

/-- Explicit hyperbolic-cosine quotient pair `(e^{-B x} / \cosh(A x), e^{B x} / \cosh(A x))`
solving the homogeneous boundary ODE system for `dmpsDrift σ Γ` at discount $\alpha$. -/
theorem dmps_satisfiesHomogeneousBoundaryODE {σ α Γ : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hΓ : 0 < Γ) :
    SatisfiesHomogeneousBoundaryODE σ (dmpsDrift σ Γ) α
      (fun x ↦ dmpsSumPhi σ α Γ x / dmpsDoobF σ Γ x)
      (fun x ↦ dmpsSumEta σ α Γ x / dmpsDoobF σ Γ x) := by
  rw [← doobModifiedDrift_dmpsDoobF hσ hΓ]
  have hsum := dmpsSum_satisfiesHomogeneousBoundaryODE hσ hα hΓ
  rcases satisfiesHomogeneousBoundaryODE_iff.mp hsum with ⟨-, -, -, -, -, hφ_top, hη_bot⟩
  have hle : ∀ u : ℝ → ℝ, ∀ x : ℝ, ‖u x / dmpsDoobF σ Γ x‖ ≤ ‖u x‖ := fun u x ↦ by
    simp only [Real.norm_eq_abs, dmpsDoobF_apply, abs_div, abs_of_pos (Real.cosh_pos _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_cosh _)
  have htop : Tendsto (fun x ↦ dmpsSumPhi σ α Γ x / dmpsDoobF σ Γ x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (hle (dmpsSumPhi σ α Γ)) (tendsto_zero_iff_norm_tendsto_zero.mp hφ_top))
  have hbot : Tendsto (fun x ↦ dmpsSumEta σ α Γ x / dmpsDoobF σ Γ x) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (hle (dmpsSumEta σ α Γ)) (tendsto_zero_iff_norm_tendsto_zero.mp hη_bot))
  exact satisfiesHomogeneousBoundaryODE_div_doob (dmps_isPositiveDoobHarmonic hσ hΓ) hsum htop hbot

private lemma dmps_branch_coeff_eq {σ α B a x S : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hprod : σ ^ 2 * (B - a) * (B + a) = 2 * α) :
    (2 * B / ((1 / 2) * Real.exp (-B * x) *
        ((B + a) * Real.exp (a * x) + (B - a) * Real.exp (-a * x)))) *
      ((Real.exp (-(B - a) * x) / (2 * σ ^ 2 * B)) * ((1 / (B - a)) * S)) =
    (2 / (2 * α + σ ^ 2 * (B - a) ^ 2 * Real.exp (-2 * a * x))) * S := by
  let ea : ℝ := Real.exp (a * x)
  let ema : ℝ := Real.exp (-a * x)
  let emB : ℝ := Real.exp (-B * x)
  let den : ℝ := 2 * α + σ ^ 2 * (B - a) ^ 2 * Real.exp (-2 * a * x)
  let D : ℝ := (B + a) * ea + (B - a) * ema
  have hden_pos : 0 < den := by dsimp [den]; positivity
  have hexp_split : Real.exp (-(B - a) * x) = emB * ea := by
    dsimp [emB, ea]; rw [← Real.exp_add]; ring_nf
  have hexp_inv : ea * ema = 1 := by
    dsimp [ea, ema]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hexp_2a : ema * ema = Real.exp (-2 * a * x) := by
    dsimp [ema]; rw [← Real.exp_add]; ring_nf
  have hkey : D * (σ ^ 2 * (B - a)) = ea * den := by
    calc
      D * (σ ^ 2 * (B - a))
          = ea * (σ ^ 2 * (B - a) * (B + a)) + σ ^ 2 * (B - a) ^ 2 * ema * 1 := by dsimp [D]; ring
      _ = ea * (2 * α) + σ ^ 2 * (B - a) ^ 2 * ema * (ea * ema) := by rw [hprod, ← hexp_inv]
      _ = ea * (2 * α + σ ^ 2 * (B - a) ^ 2 * (ema * ema)) := by ring
      _ = ea * den := by rw [hexp_2a]
  rw [hexp_split]
  change (2 * B / ((1 / 2) * emB * D)) * ((emB * ea / (2 * σ ^ 2 * B)) * ((1 / (B - a)) * S)) =
    (2 / den) * S
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [div_mul_div_comm, div_mul_div_comm,
    show (1 / 2) * emB * D * (2 * σ ^ 2 * B) * (B - a) = B * emB * (D * (σ ^ 2 * (B - a))) by ring,
    hkey, div_eq_div_iff (mul_ne_zero (mul_ne_zero hB.ne' (Real.exp_ne_zero _))
      (mul_ne_zero (Real.exp_ne_zero _) hden_pos.ne')) hden_pos.ne']
  ring

/-- Exact closed-form evaluation of `doobGittinsFormula` on `(dmpsSumPhi, dmpsSumEta, dmpsDoobF)`
as the two-branch Laplace representation `dmpsGittinsFormula`. -/
theorem doobGittinsFormula_dmps_eq {h : ℝ → ℝ} {α k K Γ σ : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hΓ : 0 < Γ) (hσ : 0 < σ) (x : ℝ) :
    doobGittinsFormula σ h (dmpsSumPhi σ α Γ) (dmpsSumEta σ α Γ) (dmpsDoobF σ Γ) x =
      dmpsGittinsFormula σ α Γ h x := by
  have hα : 0 < α := hadm.1
  let A : ℝ := dmpsRateA σ Γ
  let B : ℝ := dmpsRateB σ α Γ
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  have hAB_lt : A < B := div_lt_div_of_pos_right
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)) hσ
  have hBA_sub_pos : 0 < B - A := sub_pos.mpr hAB_lt
  have hB_pos : 0 < B := hA_pos.trans hAB_lt
  have hBA_add_pos : 0 < B + A := add_pos hB_pos hA_pos
  have hprod_BA : σ ^ 2 * (B - A) * (B + A) = 2 * α := by
    have hA2 : A ^ 2 = 2 * Γ / σ ^ 2 := by
      change (dmpsRateA σ Γ) ^ 2 = _; rw [dmpsRateA_apply, div_pow, Real.sq_sqrt (by positivity)]
    have hB2 : B ^ 2 = 2 * (α + Γ) / σ ^ 2 := by
      change (dmpsRateB σ α Γ) ^ 2 = _; rw [dmpsRateB_apply, div_pow, Real.sq_sqrt (by positivity)]
    calc
      σ ^ 2 * (B - A) * (B + A) = σ ^ 2 * (B ^ 2 - A ^ 2) := by ring
      _ = σ ^ 2 * (2 * α / σ ^ 2) := by rw [hB2, hA2]; ring_nf
      _ = 2 * α := mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')
  have hw_pair : ∀ s, wronskian (dmpsSumPhi σ α Γ) (dmpsSumEta σ α Γ) s = 2 * B := fun s ↦ by
    rw [dmpsSumPhi_def, dmpsSumEta_def]; exact wronskian_exp_neg_pos B s
  have hw_F : wronskian (dmpsSumPhi σ α Γ) (dmpsDoobF σ Γ) x =
      (1 / 2) * Real.exp (-B * x) *
        ((B + A) * Real.exp (A * x) + (B - A) * Real.exp (-A * x)) := by
    have hdF : HasDerivAt (dmpsDoobF σ Γ) (A * Real.sinh (A * x)) x := by
      rw [dmpsDoobF_def]; exact hasDerivAt_cosh_const_mul A x
    rw [wronskian_apply, hdF.deriv, dmpsDoobF_apply, dmpsSumPhi_def,
      congrFun (deriv_exp_const_mul (-B)) x]
    change Real.exp (-B * x) * (A * Real.sinh (A * x)) -
        -B * Real.exp (-B * x) * Real.cosh (A * x) = _
    rw [Real.sinh_eq, Real.cosh_eq, ← neg_mul A x]; ring
  rw [doobGittinsFormula_apply, hw_pair x, hw_F]
  simp_rw [hw_pair]
  have hint_split : (fun s ↦ (2 * h s * dmpsSumPhi σ α Γ s * dmpsDoobF σ Γ s) /
        (σ ^ 2 * (2 * B))) =
      fun s ↦ (Real.exp (-(B - A) * x) / (2 * σ ^ 2 * B)) *
          (h s * Real.exp (-(B - A) * (s - x))) +
        (Real.exp (-(B + A) * x) / (2 * σ ^ 2 * B)) *
          (h s * Real.exp (-(B + A) * (s - x))) := by
    ext s; rw [dmpsSumPhi_apply, dmpsDoobF_apply]
    change (2 * h s * Real.exp (-B * s) * Real.cosh (A * s)) / (σ ^ 2 * (2 * B)) = _
    rw [Real.cosh_eq]
    have hexp1 : Real.exp (-B * s) * Real.exp (A * s) =
        Real.exp (-(B - A) * x) * Real.exp (-(B - A) * (s - x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hexp2 : Real.exp (-B * s) * Real.exp (-(A * s)) =
        Real.exp (-(B + A) * x) * Real.exp (-(B + A) * (s - x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc
      (2 * h s * Real.exp (-B * s) * ((Real.exp (A * s) + Real.exp (-(A * s))) / 2)) /
          (σ ^ 2 * (2 * B))
          = (2 * (h s * (Real.exp (-B * s) * Real.exp (A * s) +
              Real.exp (-B * s) * Real.exp (-(A * s))))) / (2 * (2 * σ ^ 2 * B)) := by ring
      _ = (h s * (Real.exp (-B * s) * Real.exp (A * s) +
            Real.exp (-B * s) * Real.exp (-(A * s)))) / (2 * σ ^ 2 * B) :=
          mul_div_mul_left _ _ two_ne_zero
      _ = (Real.exp (-(B - A) * x) / (2 * σ ^ 2 * B)) *
            (h s * Real.exp (-(B - A) * (s - x))) +
          (Real.exp (-(B + A) * x) / (2 * σ ^ 2 * B)) *
            (h s * Real.exp (-(B + A) * (s - x))) := by rw [hexp1, hexp2]; ring
  have hint_minus : IntegrableOn (fun s ↦ (Real.exp (-(B - A) * x) / (2 * σ ^ 2 * B)) *
      (h s * Real.exp (-(B - A) * (s - x)))) (Ioi x) :=
    (integrableOn_mul_exp_neg_sub hadm hBA_sub_pos x).const_mul _
  have hint_plus : IntegrableOn (fun s ↦ (Real.exp (-(B + A) * x) / (2 * σ ^ 2 * B)) *
      (h s * Real.exp (-(B + A) * (s - x)))) (Ioi x) :=
    (integrableOn_mul_exp_neg_sub hadm hBA_add_pos x).const_mul _
  rw [hint_split, MeasureTheory.integral_add hint_minus hint_plus, integral_const_mul,
    integral_const_mul, integral_Ioi_mul_exp_neg_sub hBA_sub_pos h x,
    integral_Ioi_mul_exp_neg_sub hBA_add_pos h x, mul_add, dmpsGittinsFormula_apply,
    dmpsRhoMinus_apply, dmpsRhoPlus_apply, dmpsQuadMinus_apply, dmpsQuadPlus_apply]
  have hc_minus := dmps_branch_coeff_eq (S := dmpsQuadMinus σ α Γ h x) (x := x)
    hα hB_pos hprod_BA
  rw [dmpsQuadMinus_apply] at hc_minus
  have hc_plus := dmps_branch_coeff_eq (a := -A) (S := dmpsQuadPlus σ α Γ h x) (x := x) hα hB_pos
    (by linear_combination hprod_BA : σ ^ 2 * (B - -A) * (B + -A) = 2 * α)
  simp only [sub_neg_eq_add, neg_neg, dmpsQuadPlus_apply] at hc_plus
  rw [show (B + -A) * Real.exp (-A * x) + (B + A) * Real.exp (A * x) =
        (B + A) * Real.exp (A * x) + (B - A) * Real.exp (-A * x) by ring,
      show -2 * -A * x = 2 * A * x by ring] at hc_plus
  exact congrArg₂ (· + ·) hc_minus hc_plus

/-- For every admissible reward structure $(h, \alpha, k, K)$, $\Gamma > 0$, $\sigma > 0$, and
homogeneous boundary ODE pair $(\varphi_{\alpha, \Gamma}, \eta_{\alpha, \Gamma})$ of
`dmpsDrift σ Γ`, `gittinsAnalyticFormula` coincides with `dmpsGittinsFormula`. -/
theorem gittinsAnalyticFormula_dmps_eq {h : ℝ → ℝ} {α k K Γ σ : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hΓ : 0 < Γ) (hσ : 0 < σ)
    {φαΓ ηαΓ : ℝ → ℝ}
    (hode : SatisfiesHomogeneousBoundaryODE σ (dmpsDrift σ Γ) α φαΓ ηαΓ) (x : ℝ) :
    gittinsAnalyticFormula σ h φαΓ ηαΓ x = dmpsGittinsFormula σ α Γ h x := by
  have hode_mod : SatisfiesHomogeneousBoundaryODE σ (doobModifiedDrift σ 0 (dmpsDoobF σ Γ)) α
      φαΓ ηαΓ := by rwa [doobModifiedDrift_dmpsDoobF hσ hΓ]
  rw [gittinsAnalyticFormula_eq_doobGittinsFormula hσ hΓ hadm.1 continuous_const
    (dmps_isPositiveDoobHarmonic hσ hΓ) hode_mod
    (dmpsSum_satisfiesHomogeneousBoundaryODE hσ hadm.1 hΓ) h x]
  exact doobGittinsFormula_dmps_eq hadm hΓ hσ x

/-- Combined analytic DMPS Gittins theorem: under $0 < \Gamma < \alpha / 2$ and $\sigma > 0$,
`dmpsDrift σ Γ` satisfies the strict Karatzas drift-derivative condition, admits an explicit
hyperbolic-cosine quotient homogeneous boundary ODE pair, and every homogeneous boundary ODE pair
evaluates `gittinsAnalyticFormula` to `dmpsGittinsFormula`. -/
theorem dmps_analytic_gittins {h : ℝ → ℝ} {α k K Γ σ : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hΓ : 0 < Γ) (hσ : 0 < σ)
    (hΓα : Γ < α / 2) :
    SatisfiesStrictKaratzasCondition (dmpsDrift σ Γ) α ((α - 2 * Γ) / 2) (α + 1) ∧
      SatisfiesHomogeneousBoundaryODE σ (dmpsDrift σ Γ) α
        (fun x ↦ dmpsSumPhi σ α Γ x / dmpsDoobF σ Γ x)
        (fun x ↦ dmpsSumEta σ α Γ x / dmpsDoobF σ Γ x) ∧
      ∀ φαΓ ηαΓ : ℝ → ℝ, SatisfiesHomogeneousBoundaryODE σ (dmpsDrift σ Γ) α φαΓ ηαΓ →
        ∀ x : ℝ, gittinsAnalyticFormula σ h φαΓ ηαΓ x = dmpsGittinsFormula σ α Γ h x :=
  ⟨dmps_satisfiesStrictKaratzasCondition hσ hΓ hΓα,
    dmps_satisfiesHomogeneousBoundaryODE hσ hadm.1 hΓ,
    fun _ _ hode x ↦ gittinsAnalyticFormula_dmps_eq hadm hΓ hσ hode x⟩

end Papers.arxiv_2311_13461
