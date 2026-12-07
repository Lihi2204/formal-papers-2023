module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.SubalgebraCanonicalCoords

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Full-Algebra Canonical Coordinates $(s_1, r_1)$ and Step-Wise Reduction

This module formalizes the canonical coordinates $(s_1, r_1) = (K \ln r_2, v)$ for the reduced
translation generator $\tilde{X}_z = \frac{1}{K} r_2 \partial_{r_2}$ on $(r_2, v)$-space, the
coordinate-change identity
$\frac{1}{K r_2^{Kp}}\frac{\mathrm{d}r_1}{\mathrm{d}s_2} =
-K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1}$,
and the reduction of the integrable autonomous second-order ODE class $w = F_{zG}(r_1)$ to the
autonomous first-order ODE $K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1} = F_{zG}(r_1) - (Kp + 1)r_1^2$
via the inverse function theorem (`HasStrictDerivAt.localInverse`) from Section 3.2,
Supplementary Material Section 2.2, and Supplementary Material Section 6.2 of Borgqvist, Ohlsson,
Zhou, and Baker (`arXiv:2310.08296v2`).

## Main declarations

* `Papers.«arxiv-2310.08296».reducedTranslationGenerator`,
  `Papers.«arxiv-2310.08296».canonicalS1`,
  `Papers.«arxiv-2310.08296».reducedTranslationGenerator_act_canonicalS1`,
  `Papers.«arxiv-2310.08296».reducedTranslationGenerator_act_r1`,
  `Papers.«arxiv-2310.08296».deriv_canonicalS1_invariantR2`,
  `Papers.«arxiv-2310.08296».lonely_term_eq_neg_mul_deriv_s1`: reduced translation generator
  $\tilde{X}_z$ on `Manifold.PointVectorField 1`, canonical coordinates $(s_1, r_1)$, and the
  chain-rule coordinate-change identity from $s_2$ to $s_1$.
* `Papers.«arxiv-2310.08296».reducedW`,
  `Papers.«arxiv-2310.08296».SatisfiesReducedFirstOrderODE`,
  `Papers.«arxiv-2310.08296».reducedW_eq_iff_satisfiesReducedFirstOrderODE`,
  `Papers.«arxiv-2310.08296».sub_lonely_term_eq_reducedW`,
  `Papers.«arxiv-2310.08296».invariantW_eq_reducedW_term`: reduced expression for $w(s_1, r_1)$
  and equivalence with the autonomous first-order ODE.
* `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE_of_deg`,
  `Papers.«arxiv-2310.08296».not_satisfiesAutonomousClassAt_of_isolated_singular_chart`:
  inverse-function-theorem equivalence in the non-degenerate regime $u'/u + 1/K \neq 0$,
  locally constant-zero-$r_1$ branch, and isolated-critical-point counterexample.

## Source correspondence

* Section 3.2, Eqs. `eq:canonical_full_article`, `eq:ODE_general_class`:
  `Papers.«arxiv-2310.08296».canonicalS1`,
  `Papers.«arxiv-2310.08296».SatisfiesReducedFirstOrderODE`,
  `Papers.«arxiv-2310.08296».reducedW_eq_iff_satisfiesReducedFirstOrderODE`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE`.
* Supplementary Material Section 2.2, Eqs. `eq:X_tilde`, `eq:canonical_full`, `eq:w_ODE`:
  `Papers.«arxiv-2310.08296».reducedTranslationGenerator`,
  `Papers.«arxiv-2310.08296».reducedTranslationGenerator_act_canonicalS1`,
  `Papers.«arxiv-2310.08296».reducedTranslationGenerator_act_r1`,
  `Papers.«arxiv-2310.08296».reducedW`, `Papers.«arxiv-2310.08296».sub_lonely_term_eq_reducedW`.
* Supplementary Material Section 6.2, Eqs. `eq:infinitesimals_tilde`–`eq:lonely_term_updated`:
  `Papers.«arxiv-2310.08296».deriv_canonicalS1_invariantR2`,
  `Papers.«arxiv-2310.08296».lonely_term_eq_neg_mul_deriv_s1`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Canonical Coordinates $(s_1, r_1)$ of the Reduced Translation Generator -/

/-- The translation generator $X_z = \partial_z$ restricted to the invariants $(r_2, v)$ of $X_G$,
represented on `Manifold.PointVectorField 1` as $\tilde{X}_z = \frac{1}{K} r_2 \partial_{r_2}$. -/
noncomputable def reducedTranslationGenerator (K : ℝ) : Manifold.PointVectorField 1 :=
  planarField (fun r₂ _ ↦ (1 / K) * r₂) (fun _ _ ↦ 0)

theorem reducedTranslationGenerator_def (K : ℝ) :
    reducedTranslationGenerator K = planarField (fun r₂ _ ↦ (1 / K) * r₂) (fun _ _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem planarXi_reducedTranslationGenerator (K r₂ v : ℝ) :
    planarXi (reducedTranslationGenerator K) r₂ v = (1 / K) * r₂ := by
  rw [reducedTranslationGenerator_def, planarXi_planarField]

@[simp, grind =]
theorem planarEta_reducedTranslationGenerator (K r₂ v : ℝ) :
    planarEta (reducedTranslationGenerator K) r₂ v = 0 := by
  rw [reducedTranslationGenerator_def, planarEta_planarField]

/-- The independent canonical coordinate $s_1(r_2) = K \ln(r_2)$ for the reduced translation
generator $\tilde{X}_z = \frac{1}{K} r_2 \partial_{r_2}$ on $(r_2, v)$-space. -/
noncomputable def canonicalS1 (K r₂ : ℝ) : ℝ :=
  K * Real.log r₂

theorem canonicalS1_def (K r₂ : ℝ) :
    canonicalS1 K r₂ = K * Real.log r₂ := by rfl

@[simp, grind =]
theorem canonicalS1_apply (K r₂ : ℝ) :
    canonicalS1 K r₂ = K * Real.log r₂ := by rfl

private lemma hasDerivAt_canonicalS1 {K r₂ : ℝ} (hr₂ : r₂ ≠ 0) :
    HasDerivAt (canonicalS1 K) (K * r₂⁻¹) r₂ := by
  have hd := (Real.hasDerivAt_log hr₂).const_mul K
  have hfn : (fun r : ℝ ↦ K * Real.log r) = canonicalS1 K := by
    ext r; rw [canonicalS1_def]
  rwa [hfn] at hd

/-- The canonical coordinate $s_1(r_2) = K \ln(r_2)$ satisfies $\tilde{X}_z(s_1) = 1$ for
$K \neq 0$ and $r_2 \neq 0$. -/
theorem reducedTranslationGenerator_act_canonicalS1 {K r₂ : ℝ} (v : ℝ)
    (hK : K ≠ 0) (hr₂ : r₂ ≠ 0) :
    planarAct (reducedTranslationGenerator K) (fun r₂' _ ↦ canonicalS1 K r₂') r₂ v = 1 := by
  have h_diff : DifferentiableAt ℝ
      (Function.uncurry fun r₂' (_ : ℝ) ↦ canonicalS1 K r₂') (r₂, v) := by
    change DifferentiableAt ℝ (canonicalS1 K ∘ Prod.fst) (r₂, v)
    exact (hasDerivAt_canonicalS1 hr₂).differentiableAt.comp (r₂, v) differentiableAt_fst
  rw [planarAct_eq_coord_sum (reducedTranslationGenerator K) h_diff,
    planarXi_reducedTranslationGenerator, planarEta_reducedTranslationGenerator,
    (hasDerivAt_canonicalS1 hr₂).deriv, deriv_const, mul_zero, add_zero]
  field_simp

/-- The first-order invariant $r_1 = v$ is a zeroth-order invariant of the reduced translation
generator $\tilde{X}_z$: $\tilde{X}_z(r_1) = 0$. -/
@[simp, grind =]
theorem reducedTranslationGenerator_act_r1 (K r₂ v : ℝ) :
    planarAct (reducedTranslationGenerator K) (fun _ v' ↦ v') r₂ v = 0 := by
  have h_diff : DifferentiableAt ℝ
      (Function.uncurry fun (_ : ℝ) (v' : ℝ) ↦ v') (r₂, v) := differentiableAt_snd
  rw [planarAct_eq_coord_sum (reducedTranslationGenerator K) h_diff,
    planarXi_reducedTranslationGenerator, planarEta_reducedTranslationGenerator,
    deriv_const, mul_zero, zero_mul, add_zero]

private lemma hasDerivAt_canonicalS1_invariantR2 {K z : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u z) (hu_ne : u z ≠ 0) :
    HasDerivAt (fun z' ↦ canonicalS1 K (invariantR2 K z' (u z')))
      (K * (deriv u z / u z + 1 / K)) z := by
  have hexp : HasDerivAt (fun z' ↦ Real.exp (z' / K)) (Real.exp (z / K) * (1 / K)) z :=
    ((hasDerivAt_id z).div_const K).exp
  have hr2 : HasDerivAt (fun z' ↦ invariantR2 K z' (u z'))
      (deriv u z * Real.exp (z / K) + u z * (Real.exp (z / K) * (1 / K))) z := by
    have hmul := hu.hasDerivAt.mul hexp
    have h_fn : (fun z' ↦ u z' * Real.exp (z' / K)) = fun z' ↦ invariantR2 K z' (u z') := by
      ext z'
      rw [invariantR2_def]
    change HasDerivAt (fun z' ↦ u z' * Real.exp (z' / K)) _ z at hmul
    rw [h_fn] at hmul
    exact hmul
  have hr2_ne : invariantR2 K z (u z) ≠ 0 := by
    rw [invariantR2_def]
    exact mul_ne_zero hu_ne (Real.exp_ne_zero (z / K))
  have hlog := (hr2.log hr2_ne).const_mul K
  have h_fn : (fun x ↦ K * Real.log (invariantR2 K x (u x))) =
      fun z' ↦ canonicalS1 K (invariantR2 K z' (u z')) := by
    ext z'
    rw [canonicalS1_def]
  change HasDerivAt (fun x ↦ K * Real.log (invariantR2 K x (u x))) _ z at hlog
  rw [h_fn] at hlog
  convert hlog using 1
  rw [invariantR2_def]
  have hexp_ne : Real.exp (z / K) ≠ 0 := Real.exp_ne_zero (z / K)
  field_simp

/-- Along any differentiable curve $u(z)$ with $u(z) \neq 0$, the derivative of
$s_1(r_2(z, u(z))) = K \ln(u(z)\exp(z/K))$ with respect to $z$ is
$\frac{\mathrm{d}s_1}{\mathrm{d}z} = K\left(\frac{u'(z)}{u(z)} + \frac{1}{K}\right)$. -/
theorem deriv_canonicalS1_invariantR2 {K z : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u z) (hu_ne : u z ≠ 0) :
    deriv (fun z' ↦ canonicalS1 K (invariantR2 K z' (u z'))) z =
      K * (deriv u z / u z + 1 / K) :=
  (hasDerivAt_canonicalS1_invariantR2 hu hu_ne).deriv

/-- The coordinate-change identity
$\frac{1}{K r_2(z, u(z))^{Kp}}\frac{\mathrm{d}r_1}{\mathrm{d}s_1}
\left(\frac{\mathrm{d}s_1/\mathrm{d}z}{\mathrm{d}s_2/\mathrm{d}z}\right) =
-K r_1(u(z), u'(z))\frac{\mathrm{d}r_1}{\mathrm{d}s_1}$
transforming the derivative term in $w$ from $(s_2, r_2)$ to full canonical coordinates
$(s_1, r_1)$ for $u(z) > 0$, $K \neq 0$, and $p \neq 0$. -/
theorem lonely_term_eq_neg_mul_deriv_s1 {K p z : ℝ} {u : ℝ → ℝ} (dr₁_ds₁ : ℝ)
    (hu : DifferentiableAt ℝ u z) (hu_pos : 0 < u z) (hK : K ≠ 0) (hp : p ≠ 0) :
    (1 / (K * (invariantR2 K z (u z)) ^ (K * p))) *
      (dr₁_ds₁ *
        (deriv (fun z' ↦ canonicalS1 K (invariantR2 K z' (u z'))) z /
          deriv (canonicalS2 K p) z)) =
      -K * invariantR1 K p (u z) (deriv u z) * dr₁_ds₁ := by
  rw [deriv_canonicalS1_invariantR2 hu hu_pos.ne', deriv_canonicalS2 z hp]
  have h_r2_pow : (invariantR2 K z (u z)) ^ (K * p) = (u z) ^ (K * p) * Real.exp (p * z) := by
    rw [invariantR2_def, Real.mul_rpow hu_pos.le (Real.exp_pos (z / K)).le, ← Real.exp_mul]
    congr 2
    field_simp
  rw [h_r2_pow, invariantR1_def]
  have hu_pow_ne : (u z) ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu_pos (K * p)).ne'
  have hexp_pos : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero (p * z)
  have hexp_neg : Real.exp (-p * z) ≠ 0 := Real.exp_ne_zero (-p * z)
  have hexp_prod : Real.exp (p * z) * Real.exp (-p * z) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    1 / (K * (u z ^ (K * p) * Real.exp (p * z))) *
        (dr₁_ds₁ * (K * (deriv u z / u z + 1 / K) / (-(1 / K) * Real.exp (-p * z))))
        = (-K * ((1 / u z ^ (K * p)) * (deriv u z / u z + 1 / K)) * dr₁_ds₁) /
            (Real.exp (p * z) * Real.exp (-p * z)) := by
          field_simp
    _ = -K * ((1 / u z ^ (K * p)) * (deriv u z / u z + 1 / K)) * dr₁_ds₁ := by
          rw [hexp_prod, div_one]

/-! ### 2. Reduced Autonomous First-Order ODE in Canonical Coordinates $(s_1, r_1)$ -/

/-- Expression $w(s_1, r_1) = (Kp + 1)r_1^2 + K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1}$ for the
second-order differential invariant $w$ in full canonical coordinates $(s_1, r_1)$. -/
def reducedW (K p r₁ dr₁_ds₁ : ℝ) : ℝ :=
  (K * p + 1) * r₁ ^ 2 + K * r₁ * dr₁_ds₁

theorem reducedW_def (K p r₁ dr₁_ds₁ : ℝ) :
    reducedW K p r₁ dr₁_ds₁ = (K * p + 1) * r₁ ^ 2 + K * r₁ * dr₁_ds₁ := by rfl

@[simp, grind =]
theorem reducedW_apply (K p r₁ dr₁_ds₁ : ℝ) :
    reducedW K p r₁ dr₁_ds₁ = (K * p + 1) * r₁ ^ 2 + K * r₁ * dr₁_ds₁ := by rfl

/-- Substituting $\frac{1}{K r_2^{Kp}}\frac{\mathrm{d}r_1}{\mathrm{d}s_2} =
-K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1}$
into $w = (Kp + 1)r_1^2 - \frac{1}{K r_2^{Kp}}\frac{\mathrm{d}r_1}{\mathrm{d}s_2}$ yields
`reducedW K p r₁ dr₁_ds₁`. -/
theorem sub_lonely_term_eq_reducedW {K p z : ℝ} {u : ℝ → ℝ} (dr₁_ds₁ : ℝ)
    (hu : DifferentiableAt ℝ u z) (hu_pos : 0 < u z) (hK : K ≠ 0) (hp : p ≠ 0) :
    (K * p + 1) * (invariantR1 K p (u z) (deriv u z)) ^ 2 -
      (1 / (K * (invariantR2 K z (u z)) ^ (K * p))) *
        (dr₁_ds₁ *
          (deriv (fun z' ↦ canonicalS1 K (invariantR2 K z' (u z'))) z /
            deriv (canonicalS2 K p) z)) =
      reducedW K p (invariantR1 K p (u z) (deriv u z)) dr₁_ds₁ := by
  rw [lonely_term_eq_neg_mul_deriv_s1 dr₁_ds₁ hu hu_pos hK hp, reducedW_def]
  ring

/-- The reduced autonomous first-order ODE
$K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1} = F_{zG}(r_1) - (Kp + 1)r_1^2$ obtained by expressing
$w = F_{zG}(r_1)$ in full canonical coordinates $(s_1, r_1)$. -/
def SatisfiesReducedFirstOrderODE (K p : ℝ) (F_zG : ℝ → ℝ) (r₁ dr₁_ds₁ : ℝ) : Prop :=
  K * r₁ * dr₁_ds₁ = F_zG r₁ - (K * p + 1) * r₁ ^ 2

theorem satisfiesReducedFirstOrderODE_def (K p : ℝ) (F_zG : ℝ → ℝ) (r₁ dr₁_ds₁ : ℝ) :
    SatisfiesReducedFirstOrderODE K p F_zG r₁ dr₁_ds₁ =
      (K * r₁ * dr₁_ds₁ = F_zG r₁ - (K * p + 1) * r₁ ^ 2) := by rfl

@[simp, grind =]
theorem satisfiesReducedFirstOrderODE_iff (K p : ℝ) (F_zG : ℝ → ℝ) (r₁ dr₁_ds₁ : ℝ) :
    SatisfiesReducedFirstOrderODE K p F_zG r₁ dr₁_ds₁ ↔
      K * r₁ * dr₁_ds₁ = F_zG r₁ - (K * p + 1) * r₁ ^ 2 := by rfl

/-- The invariant equation $w(s_1, r_1) = F_{zG}(r_1)$ is equivalent to the reduced autonomous
first-order ODE $K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1} = F_{zG}(r_1) - (Kp + 1)r_1^2$. -/
theorem reducedW_eq_iff_satisfiesReducedFirstOrderODE (K p : ℝ) (F_zG : ℝ → ℝ)
    (r₁ dr₁_ds₁ : ℝ) :
    reducedW K p r₁ dr₁_ds₁ = F_zG r₁ ↔
      SatisfiesReducedFirstOrderODE K p F_zG r₁ dr₁_ds₁ := by
  rw [reducedW_def, satisfiesReducedFirstOrderODE_iff]
  constructor <;> intro h <;> linarith

/-- Differential identity expressing $w(u, u', u'')$ in terms of $r_1(u, u')$ and
$\frac{\mathrm{d}}{\mathrm{d}z} r_1(u(z), u'(z))$:
$w = (Kp + 1)r_1^2 + \frac{1}{u^{Kp}}\frac{\mathrm{d}r_1}{\mathrm{d}z}$. -/
theorem invariantW_eq_reducedW_term {K p z : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u z) (hdu : DifferentiableAt ℝ (deriv u) z) (hu_pos : 0 < u z) :
    invariantW K p (u z) (deriv u z) (deriv (deriv u) z) =
      (K * p + 1) * (invariantR1 K p (u z) (deriv u z)) ^ 2 +
        (1 / (u z) ^ (K * p)) * deriv (fun z' ↦ invariantR1 K p (u z') (deriv u z')) z := by
  have hu_ne : u z ≠ 0 := hu_pos.ne'
  have hrpow_pos : 0 < (u z) ^ (K * p) := Real.rpow_pos_of_pos hu_pos (K * p)
  have hrpow_ne : (u z) ^ (K * p) ≠ 0 := hrpow_pos.ne'
  have hd_rpow := (hu.hasDerivAt.rpow_const (p := K * p) (Or.inl hu_ne)).inv hrpow_ne
  have hd_quot := (hdu.hasDerivAt.div hu.hasDerivAt hu_ne).add_const (1 / K)
  have hd_prod := hd_rpow.mul hd_quot
  have h_fn :
      (fun z' ↦ ((u z') ^ (K * p))⁻¹ * (deriv u z' / u z' + 1 / K)) =
        fun z' ↦ invariantR1 K p (u z') (deriv u z') := by
    ext z'
    simp only [invariantR1_def, one_div]
  change HasDerivAt (fun z' ↦ ((u z') ^ (K * p))⁻¹ * (deriv u z' / u z' + 1 / K)) _ z at hd_prod
  rw [h_fn] at hd_prod
  rw [hd_prod.deriv, invariantW_def, invariantR1_def]
  rw [Pi.inv_apply, Pi.div_apply]
  have hrpow_sub : (u z) ^ (K * p - 1) = (u z) ^ (K * p) / u z := by
    rw [Real.rpow_sub hu_pos, Real.rpow_one]
  have hrpow_add : (u z) ^ (2 * K * p + 1) = (u z) ^ (K * p) * ((u z) ^ (K * p) * u z) := by
    have h2 : 2 * K * p + 1 = K * p + (K * p + 1) := by ring
    rw [h2, Real.rpow_add hu_pos, Real.rpow_add hu_pos, Real.rpow_one]
  rw [hrpow_sub, hrpow_add]
  field_simp
  ring

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (deriv f) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ f z' 1) z :=
    h1.clm_apply (differentiableAt_const (1 : ℝ))
  simpa only [fderiv_apply_one_eq_deriv] using h2

private lemma satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE_of_chart
    {K p z : ℝ} {F_zG u r₁ : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u z)
    (hdu : DifferentiableAt ℝ (deriv u) z)
    (hu_pos : 0 < u z)
    (hr₁ : DifferentiableAt ℝ r₁ (canonicalS1 K (invariantR2 K z (u z))))
    (h_rel : ∀ᶠ z' in nhds z,
      invariantR1 K p (u z') (deriv u z') =
        r₁ (canonicalS1 K (invariantR2 K z' (u z')))) :
    SatisfiesAutonomousClassAt K p F_zG u z ↔
      SatisfiesReducedFirstOrderODE K p F_zG
        (invariantR1 K p (u z) (deriv u z))
        (deriv r₁ (canonicalS1 K (invariantR2 K z (u z)))) := by
  have hs1 := hasDerivAt_canonicalS1_invariantR2 (K := K) hu hu_pos.ne'
  have hcomp := hr₁.hasDerivAt.comp z hs1
  have hderiv_eq :
      deriv (fun z' ↦ invariantR1 K p (u z') (deriv u z')) z =
        deriv r₁ (canonicalS1 K (invariantR2 K z (u z))) * (K * (deriv u z / u z + 1 / K)) := by
    rw [Filter.EventuallyEq.deriv_eq h_rel]
    exact hcomp.deriv
  have hW :
      invariantW K p (u z) (deriv u z) (deriv (deriv u) z) =
        reducedW K p (invariantR1 K p (u z) (deriv u z))
          (deriv r₁ (canonicalS1 K (invariantR2 K z (u z)))) := by
    rw [invariantW_eq_reducedW_term hu hdu hu_pos, hderiv_eq, reducedW_def, invariantR1_def]
    ring
  rw [satisfiesAutonomousClassAt_iff_invariantW_eq F_zG u z hu_pos, hW,
    reducedW_eq_iff_satisfiesReducedFirstOrderODE]

/-- **Equivalence with the reduced first-order ODE in the non-degenerate chart regime**: for any
$C^2$ curve $u$ with $u(z) > 0$, $K \neq 0$, and non-zero canonical coordinate derivative
$\frac{u'(z)}{u(z)} + \frac{1}{K} \neq 0$, the inverse function theorem
(`HasStrictDerivAt.localInverse`) yields a local function $r_1(s_1)$ differentiable at
$s_1(z) = K\ln(u(z)\exp(z/K))$ representing $r_1(u(z'), u'(z')) = r_1(s_1(z'))$ near $z$ such that
`SatisfiesAutonomousClassAt K p F_zG u z` is equivalent to the reduced autonomous first-order ODE
$K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1} = F_{zG}(r_1) - (Kp + 1)r_1^2$. -/
theorem satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE
    {K p z : ℝ} (F_zG u : ℝ → ℝ)
    (hK : K ≠ 0) (hu : ContDiffAt ℝ 2 u z) (hu_pos : 0 < u z)
    (hnondeg : deriv u z / u z + 1 / K ≠ 0) :
    ∃ r₁ : ℝ → ℝ,
      DifferentiableAt ℝ r₁ (canonicalS1 K (invariantR2 K z (u z))) ∧
      (∀ᶠ z' in nhds z,
        invariantR1 K p (u z') (deriv u z') =
          r₁ (canonicalS1 K (invariantR2 K z' (u z')))) ∧
      (SatisfiesAutonomousClassAt K p F_zG u z ↔
        SatisfiesReducedFirstOrderODE K p F_zG
          (invariantR1 K p (u z) (deriv u z))
          (deriv r₁ (canonicalS1 K (invariantR2 K z (u z))))) := by
  let s1OfZ : ℝ → ℝ := fun z' ↦ canonicalS1 K (invariantR2 K z' (u z'))
  have hu1 : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hdu : DifferentiableAt ℝ (deriv u) z := differentiableAt_deriv_of_contDiffAt2 hu
  have hs1_cd : ContDiffAt ℝ 1 s1OfZ z := by
    have h_inv_cd : ContDiffAt ℝ 1 (fun z' ↦ invariantR2 K z' (u z')) z := by
      have hexp_cd : ContDiff ℝ 1 (fun z' : ℝ ↦ Real.exp (z' / K)) :=
        (contDiff_id.div_const K).exp
      have hfn : (fun z' ↦ invariantR2 K z' (u z')) = fun z' ↦ u z' * Real.exp (z' / K) := by
        ext z'; rw [invariantR2_def]
      rw [hfn]
      exact (hu.of_le (by norm_num)).mul hexp_cd.contDiffAt
    have hr2_ne : invariantR2 K z (u z) ≠ 0 := by
      rw [invariantR2_def]
      exact mul_ne_zero hu_pos.ne' (Real.exp_ne_zero (z / K))
    have hlog_cd : ContDiffAt ℝ 1 (fun z' ↦ Real.log (invariantR2 K z' (u z'))) z :=
      h_inv_cd.log hr2_ne
    have hfn_s1 : s1OfZ = fun z' ↦ K * Real.log (invariantR2 K z' (u z')) := by
      ext z'; simp only [s1OfZ, canonicalS1_def]
    rw [hfn_s1]
    exact contDiffAt_const.mul hlog_cd
  have hs1_hasDeriv : HasDerivAt s1OfZ (K * (deriv u z / u z + 1 / K)) z :=
    hasDerivAt_canonicalS1_invariantR2 hu1 hu_pos.ne'
  have hs1_strict : HasStrictDerivAt s1OfZ (K * (deriv u z / u z + 1 / K)) z :=
    hs1_cd.hasStrictDerivAt hs1_hasDeriv (by norm_num)
  have hs1'_ne : K * (deriv u z / u z + 1 / K) ≠ 0 := mul_ne_zero hK hnondeg
  let zOfS1 : ℝ → ℝ := hs1_strict.localInverse s1OfZ (K * (deriv u z / u z + 1 / K)) z hs1'_ne
  have hzOfS1_strict :
      HasStrictDerivAt zOfS1 (K * (deriv u z / u z + 1 / K))⁻¹ (s1OfZ z) :=
    hs1_strict.to_localInverse hs1'_ne
  have hzOfS1_diff : DifferentiableAt ℝ zOfS1 (s1OfZ z) :=
    hzOfS1_strict.hasDerivAt.differentiableAt
  have hleft : ∀ᶠ z' in nhds z, zOfS1 (s1OfZ z') = z' :=
    hs1_strict.eventually_left_inverse hs1'_ne
  have hz0 : zOfS1 (s1OfZ z) = z := hleft.self_of_nhds
  let r₁ : ℝ → ℝ := fun s₁ ↦ invariantR1 K p (u (zOfS1 s₁)) (deriv u (zOfS1 s₁))
  have hr₁_z_diff : DifferentiableAt ℝ (fun z' ↦ invariantR1 K p (u z') (deriv u z')) z := by
    have h_inv_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ invariantR1 K p q.1 q.2)
        (u z, deriv u z) := by
      have h3 := differentiableAt_invariantR1 (K := K) (p := p) (z := 0) (uz := deriv u z) hu_pos
      have hcomp := h3.comp (u z, deriv u z)
        ((differentiableAt_const (0 : ℝ)).prodMk (differentiableAt_fst.prodMk differentiableAt_snd))
      simpa only [Function.comp_def] using hcomp
    exact h_inv_diff.comp z (hu1.prodMk hdu)
  have hr₁_diff : DifferentiableAt ℝ r₁ (s1OfZ z) := by
    change DifferentiableAt ℝ ((fun z' ↦ invariantR1 K p (u z') (deriv u z')) ∘ zOfS1) (s1OfZ z)
    refine DifferentiableAt.comp (s1OfZ z) ?_ hzOfS1_diff
    rwa [hz0]
  have h_rel : ∀ᶠ z' in nhds z,
      invariantR1 K p (u z') (deriv u z') = r₁ (s1OfZ z') := by
    filter_upwards [hleft] with z' hz'
    simp only [r₁, hz']
  refine ⟨r₁, hr₁_diff, h_rel, ?_⟩
  exact satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE_of_chart
    hu1 hdu hu_pos hr₁_diff h_rel

/-- **Degenerate locally constant-zero-$r_1$ branch**: when $\frac{u'(z')}{u(z')} + \frac{1}{K} = 0$
on a neighbourhood of $z$, the first-order invariant $r_1$ vanishes locally identically (represented
by $r_1(s_1) = 0$) and `SatisfiesAutonomousClassAt K p F_zG u z` is equivalent to
`SatisfiesReducedFirstOrderODE K p F_zG (invariantR1 K p (u z) (deriv u z)) 0`. -/
theorem satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE_of_deg
    {K p z : ℝ} (F_zG u : ℝ → ℝ)
    (hu : DifferentiableAt ℝ u z) (hdu : DifferentiableAt ℝ (deriv u) z) (hu_pos : 0 < u z)
    (hdeg : ∀ᶠ z' in nhds z, deriv u z' / u z' + 1 / K = 0) :
    (∀ᶠ z' in nhds z, invariantR1 K p (u z') (deriv u z') = 0) ∧
    (SatisfiesAutonomousClassAt K p F_zG u z ↔
      SatisfiesReducedFirstOrderODE K p F_zG
        (invariantR1 K p (u z) (deriv u z)) (deriv (fun _ : ℝ ↦ (0 : ℝ))
          (canonicalS1 K (invariantR2 K z (u z))))) := by
  have h_rel : ∀ᶠ z' in nhds z,
      invariantR1 K p (u z') (deriv u z') = (fun _ : ℝ ↦ (0 : ℝ))
        (canonicalS1 K (invariantR2 K z' (u z'))) := by
    filter_upwards [hdeg] with z' hz'
    rw [invariantR1_def, hz', mul_zero]
  refine ⟨h_rel, ?_⟩
  exact satisfiesAutonomousClassAt_iff_satisfiesReducedFirstOrderODE_of_chart
    hu hdu hu_pos (differentiableAt_const (0 : ℝ)) h_rel

/-- **Counterexample at an isolated critical point of $s_1(z)$**: for $K = 1$, $p = 1$,
$F_{zG} = 0$, and $u(z) = \exp(-z + z^2)$ at $z = 0$, the derivative $\frac{u'(0)}{u(0)} + 1 = 0$
vanishes at $z = 0$ only. Hence $r_1(u(0), u'(0)) = 0$ makes `SatisfiesReducedFirstOrderODE`
hold trivially for every slope $\mathrm{d}r_1/\mathrm{d}s_1$, whereas $u(z)$ does not satisfy
the autonomous ODE class at $z = 0$ ($w(u(0), u'(0), u''(0)) = 2 \neq 0$). -/
theorem not_satisfiesAutonomousClassAt_of_isolated_singular_chart :
    let K : ℝ := 1
    let p : ℝ := 1
    let F_zG : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ := fun z ↦ Real.exp (-z + z ^ 2)
    0 < u 0 ∧
      deriv u 0 / u 0 + 1 / K = 0 ∧
      (∀ dr₁_ds₁ : ℝ, SatisfiesReducedFirstOrderODE K p F_zG
        (invariantR1 K p (u 0) (deriv u 0)) dr₁_ds₁) ∧
      ¬ SatisfiesAutonomousClassAt K p F_zG u 0 := by
  intro K p F_zG u
  have hu0 : u 0 = 1 := by simp [u]
  have hd1 : ∀ z : ℝ, HasDerivAt u ((-1 + 2 * z) * Real.exp (-z + z ^ 2)) z := by
    intro z
    have hq : HasDerivAt (fun z' : ℝ ↦ -z' + z' ^ 2) (-1 + 2 * z) z := by
      have hpow : HasDerivAt (fun z' : ℝ ↦ z' ^ 2) (2 * z ^ (2 - 1)) z :=
        hasDerivAt_pow 2 z
      have hlin := (hasDerivAt_id z).neg.add hpow
      change HasDerivAt (fun z' : ℝ ↦ -z' + z' ^ 2) (-1 + 2 * z ^ (2 - 1)) z at hlin
      convert hlin using 1
      ring
    have hexp := hq.exp
    rw [mul_comm] at hexp
    exact hexp
  have hdu0 : deriv u 0 = -1 := by
    have h := (hd1 0).deriv
    norm_num at h
    exact h
  have hd2 : HasDerivAt (deriv u) 3 0 := by
    have hfn : deriv u = fun z : ℝ ↦ (-1 + 2 * z) * Real.exp (-z + z ^ 2) := by
      ext z; exact (hd1 z).deriv
    rw [hfn]
    have hl : HasDerivAt (fun z : ℝ ↦ -1 + 2 * z) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (-1)
    have hr := hd1 0
    have hmul := hl.mul hr
    convert hmul using 1
    dsimp only [u]
    norm_num
  have hd2u0 : deriv (deriv u) 0 = 3 := hd2.deriv
  refine ⟨by rw [hu0]; exact zero_lt_one, ?_, ?_, ?_⟩
  · rw [hu0, hdu0]
    dsimp only [K]
    norm_num
  · intro dr₁_ds₁
    rw [satisfiesReducedFirstOrderODE_iff, invariantR1_def, hu0, hdu0]
    dsimp only [K, p, F_zG]
    norm_num
  · rw [satisfiesAutonomousClassAt_iff, autonomousClassLHS_def, autonomousClassRHS_def,
      hu0, hdu0, hd2u0]
    dsimp only [K, p, F_zG]
    norm_num

end Papers.arxiv_2310_08296
