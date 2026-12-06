module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v1),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.AutonomousODEClass

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Canonical Coordinates $(s_2, r_2)$ of the Generalised Symmetry Generator $X_G$

This module formalizes the canonical coordinates $(s_2, r_2)$ for the ideal sub-algebra
$\mathcal{L}_G = \mathrm{Span}\{X_G\}$, the inverse coordinate and derivative transformations
$z(s_2)$ and $u(s_2)$, and the canonical-coordinate expressions for the first- and second-order
differential invariants $v$ and $w$ from Section 3.2, Supplementary Material Section 2.1, and
Supplementary Material Section 6.1 of Borgqvist, Ohlsson, Zhou, and Baker (`arXiv:2310.08296v1`).

## Main declarations

* `Papers.«arxiv-2310.08296».canonicalS2`,
  `Papers.«arxiv-2310.08296».deriv_canonicalS2`,
  `Papers.«arxiv-2310.08296».generalisedGenerator_act_canonicalS2`: canonical coordinate
  $s_2(z) = \frac{1}{Kp}\exp(-pz)$ and its normalization $X_G(s_2) = 1$.
* `Papers.«arxiv-2310.08296».zFromS2`, `Papers.«arxiv-2310.08296».uFromCanonical2`,
  `Papers.«arxiv-2310.08296».uzFromCanonical2`, `Papers.«arxiv-2310.08296».uzzFromCanonical2`:
  inverse coordinate and derivative transformations from $(s_2, r_2)$ to $(z, u, u_z, u_{zz})$.
* `Papers.«arxiv-2310.08296».canonicalV`, `Papers.«arxiv-2310.08296».canonicalW`,
  `Papers.«arxiv-2310.08296».invariantR1_uFromCanonical2_eq_canonicalV`,
  `Papers.«arxiv-2310.08296».invariantW_uFromCanonical2_eq_canonicalW`,
  `Papers.«arxiv-2310.08296».deriv2_r2_eq_canonicalV`,
  `Papers.«arxiv-2310.08296».canonicalW_eq_canonicalV_sub_deriv`: canonical-coordinate expressions
  for $v$ and $w$ and their differential compatibility relation.

## Source correspondence

* Section 3.2, Eqs. `eq:canonical_coordinates_2`, `eq:r_1_canonical`:
  `Papers.«arxiv-2310.08296».canonicalS2`,
  `Papers.«arxiv-2310.08296».generalisedGenerator_act_canonicalS2`,
  `Papers.«arxiv-2310.08296».canonicalV`,
  `Papers.«arxiv-2310.08296».invariantR1_uFromCanonical2_eq_canonicalV`.
* Supplementary Material Section 2.1, Eqs. `eq:v_canonical`, `eq:w_canonical`, `eq:w_and_v`:
  `Papers.«arxiv-2310.08296».canonicalV`, `Papers.«arxiv-2310.08296».canonicalW`,
  `Papers.«arxiv-2310.08296».canonicalW_eq_canonicalV_sub_deriv`.
* Supplementary Material Section 6.1, Eqs. `eq:s_sol`–`eq:w_and_v_2`:
  `Papers.«arxiv-2310.08296».zFromS2`, `Papers.«arxiv-2310.08296».uFromCanonical2`,
  `Papers.«arxiv-2310.08296».deriv_zFromS2`, `Papers.«arxiv-2310.08296».deriv_uFromCanonical2`,
  `Papers.«arxiv-2310.08296».uzFromCanonical2`,
  `Papers.«arxiv-2310.08296».deriv_uFromCanonical2_comp_canonicalS2`,
  `Papers.«arxiv-2310.08296».deriv_uzFromCanonical2`,
  `Papers.«arxiv-2310.08296».uzzFromCanonical2`,
  `Papers.«arxiv-2310.08296».deriv2_uFromCanonical2_comp_canonicalS2`,
  `Papers.«arxiv-2310.08296».autonomousClassLHS_uFromCanonical2`,
  `Papers.«arxiv-2310.08296».uFromCanonical2_rpow_two_mul_add_one`,
  `Papers.«arxiv-2310.08296».eq_neg_canonicalV_mul`, `Papers.«arxiv-2310.08296».eq_mul_canonicalW`,
  `Papers.«arxiv-2310.08296».deriv2_r2_eq_canonicalV`,
  `Papers.«arxiv-2310.08296».canonicalW_eq_canonicalV_sub_deriv`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Canonical Coordinates $(s_2, r_2)$ of $X_G$ -/

/-- The independent canonical coordinate $s_2(z) = \frac{1}{Kp}\exp(-pz)$ associated with the
generalised symmetry generator $X_G$. -/
noncomputable def canonicalS2 (K p z : ℝ) : ℝ :=
  (1 / (K * p)) * Real.exp (-p * z)

theorem canonicalS2_def (K p z : ℝ) :
    canonicalS2 K p z = (1 / (K * p)) * Real.exp (-p * z) := by rfl

@[simp, grind =]
theorem canonicalS2_apply (K p z : ℝ) :
    canonicalS2 K p z = (1 / (K * p)) * Real.exp (-p * z) := by rfl

private lemma hasDerivAt_exp_neg_mul (p z : ℝ) :
    HasDerivAt (fun z' ↦ Real.exp (-p * z')) (-p * Real.exp (-p * z)) z := by
  have hlin : HasDerivAt (fun z' ↦ -p * z') (-p) z := by
    simpa using (hasDerivAt_id z).const_mul (-p)
  have hexp := hlin.exp
  rw [mul_comm] at hexp
  exact hexp

private lemma hasDerivAt_canonicalS2 (K p z : ℝ) :
    HasDerivAt (canonicalS2 K p) (-p * canonicalS2 K p z) z := by
  have hd : HasDerivAt (fun z' ↦ (1 / (K * p)) * Real.exp (-p * z'))
      ((1 / (K * p)) * (-p * Real.exp (-p * z))) z :=
    (hasDerivAt_exp_neg_mul p z).const_mul (1 / (K * p))
  have h_fn : (fun z' ↦ (1 / (K * p)) * Real.exp (-p * z')) = canonicalS2 K p := by
    ext z'
    rw [canonicalS2_def]
  have h_val : (1 / (K * p)) * (-p * Real.exp (-p * z)) = -p * canonicalS2 K p z := by
    rw [canonicalS2_def]
    ring
  rw [h_fn, h_val] at hd
  exact hd

/-- The derivative of the canonical coordinate $s_2(z) = \frac{1}{Kp}\exp(-pz)$ satisfies
$\frac{\mathrm{d}s_2}{\mathrm{d}z} = -p s_2(z)$. -/
theorem deriv_canonicalS2_eq_neg_mul (K p z : ℝ) :
    deriv (canonicalS2 K p) z = -p * canonicalS2 K p z :=
  (hasDerivAt_canonicalS2 K p z).deriv

/-- For $p \neq 0$, the derivative of the canonical coordinate $s_2(z) = \frac{1}{Kp}\exp(-pz)$ is
$\frac{\mathrm{d}s_2}{\mathrm{d}z} = -\frac{1}{K}\exp(-pz)$. -/
theorem deriv_canonicalS2 {K p : ℝ} (z : ℝ) (hp : p ≠ 0) :
    deriv (canonicalS2 K p) z = -(1 / K) * Real.exp (-p * z) := by
  rw [deriv_canonicalS2_eq_neg_mul, canonicalS2_def]
  field_simp

/-- For $K \neq 0$ and $p \neq 0$, multiplying $s_2(z)$ by $Kp$ recovers $\exp(-pz)$. -/
theorem mul_canonicalS2 {K p : ℝ} (z : ℝ) (hK : K ≠ 0) (hp : p ≠ 0) :
    K * p * canonicalS2 K p z = Real.exp (-p * z) := by
  rw [canonicalS2_def]
  field_simp

/-- For $K \neq 0$ and $p \neq 0$, the quantity $K p s_2(z) = \exp(-pz)$ is strictly positive. -/
theorem mul_canonicalS2_pos {K p : ℝ} (z : ℝ) (hK : K ≠ 0) (hp : p ≠ 0) :
    0 < K * p * canonicalS2 K p z := by
  rw [mul_canonicalS2 z hK hp]
  exact Real.exp_pos (-p * z)

/-- The canonical coordinate $s_2(z) = \frac{1}{Kp}\exp(-pz)$ satisfies the canonical normalization
$X_G(s_2) = 1$ for $K \neq 0$ and $p \neq 0$. -/
theorem generalisedGenerator_act_canonicalS2 {K p : ℝ} (z u : ℝ) (hK : K ≠ 0) (hp : p ≠ 0) :
    planarAct (generalisedGenerator K p) (fun z' _ ↦ canonicalS2 K p z') z u = 1 := by
  have hs_diff : DifferentiableAt ℝ
      (Function.uncurry fun z' (_ : ℝ) ↦ canonicalS2 K p z') (z, u) := by
    change DifferentiableAt ℝ (canonicalS2 K p ∘ Prod.fst) (z, u)
    exact (hasDerivAt_canonicalS2 K p z).differentiableAt.comp (z, u) differentiableAt_fst
  rw [planarAct_eq_coord_sum (generalisedGenerator K p) hs_diff,
    planarXi_generalisedGenerator, planarEta_generalisedGenerator,
    generalisedXi_def, deriv_canonicalS2 z hp, deriv_const, mul_zero, add_zero]
  have hexp : Real.exp (p * z) * Real.exp (-p * z) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    -K * Real.exp (p * z) * (-(1 / K) * Real.exp (-p * z))
        = (K * (1 / K)) * (Real.exp (p * z) * Real.exp (-p * z)) := by ring
    _ = 1 * 1 := by rw [mul_one_div_cancel hK, hexp]
    _ = 1 := mul_one 1

/-- Inverse coordinate transformation $z(s_2) = -\frac{1}{p}\ln(K p s_2)$ expressing $z$ in terms
of the canonical coordinate $s_2$. -/
noncomputable def zFromS2 (K p s₂ : ℝ) : ℝ :=
  -(1 / p) * Real.log (K * p * s₂)

theorem zFromS2_def (K p s₂ : ℝ) :
    zFromS2 K p s₂ = -(1 / p) * Real.log (K * p * s₂) := by rfl

@[simp, grind =]
theorem zFromS2_apply (K p s₂ : ℝ) :
    zFromS2 K p s₂ = -(1 / p) * Real.log (K * p * s₂) := by rfl

/-- Inverse coordinate transformation $u(s_2) = r_2(s_2) (K p s_2)^{1/(Kp)}$ expressing $u$ in
terms of the canonical coordinates $(s_2, r_2(s_2))$. -/
noncomputable def uFromCanonical2 (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) : ℝ :=
  r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))

theorem uFromCanonical2_def (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) :
    uFromCanonical2 K p r₂ s₂ = r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) := by rfl

@[simp, grind =]
theorem uFromCanonical2_apply (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) :
    uFromCanonical2 K p r₂ s₂ = r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) := by rfl

/-- Round-trip identity $z(s_2(z)) = z$ for $K \neq 0$ and $p \neq 0$. -/
theorem zFromS2_canonicalS2 {K p : ℝ} (z : ℝ) (hK : K ≠ 0) (hp : p ≠ 0) :
    zFromS2 K p (canonicalS2 K p z) = z := by
  rw [zFromS2_def, mul_canonicalS2 z hK hp, Real.log_exp]
  field_simp

/-- Round-trip identity $s_2(z(s_2)) = s_2$ for $K \neq 0$, $p \neq 0$, and $K p s_2 > 0$. -/
theorem canonicalS2_zFromS2 {K p s₂ : ℝ} (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    canonicalS2 K p (zFromS2 K p s₂) = s₂ := by
  rw [canonicalS2_def, zFromS2_def]
  have h_arg : -p * (-(1 / p) * Real.log (K * p * s₂)) = Real.log (K * p * s₂) := by
    field_simp
  rw [h_arg, Real.exp_log hs]
  field_simp

/-- Evaluating the inverse transformation $u(s_2) = r_2(s_2)(Kp s_2)^{1/(Kp)}$ at $s_2 = s_2(z)$
yields $r_2(s_2(z))\exp(-(1/K)z)$ for $K \neq 0$ and $p \neq 0$. -/
theorem uFromCanonical2_canonicalS2 {K p : ℝ} (r₂ : ℝ → ℝ) (z : ℝ) (hK : K ≠ 0) (hp : p ≠ 0) :
    uFromCanonical2 K p r₂ (canonicalS2 K p z) =
      r₂ (canonicalS2 K p z) * Real.exp (-(1 / K) * z) := by
  rw [uFromCanonical2_def, mul_canonicalS2 z hK hp, ← Real.exp_mul]
  congr 2
  field_simp

/-- Round-trip identity $r_2(z, u(s_2(z))) = r_2(s_2(z))$ for the zeroth-order invariant $r_2$ and
inverse transformation $u(s_2)$ when $K \neq 0$ and $p \neq 0$. -/
theorem invariantR2_uFromCanonical2_canonicalS2 {K p : ℝ} (r₂ : ℝ → ℝ) (z : ℝ)
    (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantR2 K z (uFromCanonical2 K p r₂ (canonicalS2 K p z)) = r₂ (canonicalS2 K p z) := by
  rw [invariantR2_def, uFromCanonical2_canonicalS2 r₂ z hK hp, mul_assoc, ← Real.exp_add]
  have h_zero : -(1 / K) * z + z / K = 0 := by ring
  rw [h_zero, Real.exp_zero, mul_one]

/-- The derivative of the inverse coordinate transformation $z(s_2) = -\frac{1}{p}\ln(K p s_2)$ is
$\frac{\mathrm{d}z}{\mathrm{d}s_2} = -\frac{1}{p s_2}$ for $K \neq 0$, $p \neq 0$, and
$s_2 \neq 0$. -/
theorem deriv_zFromS2 {K p s₂ : ℝ} (hK : K ≠ 0) (hp : p ≠ 0) (hs : s₂ ≠ 0) :
    deriv (zFromS2 K p) s₂ = -(1 / (p * s₂)) := by
  have hKps : K * p * s₂ ≠ 0 := mul_ne_zero (mul_ne_zero hK hp) hs
  have hlin : HasDerivAt (fun s ↦ K * p * s) (K * p) s₂ := by
    simpa using (hasDerivAt_id s₂).const_mul (K * p)
  have hlog : HasDerivAt (fun s ↦ Real.log (K * p * s)) ((K * p) / (K * p * s₂)) s₂ :=
    hlin.log hKps
  have hd := hlog.const_mul (-(1 / p))
  change HasDerivAt (zFromS2 K p) (-(1 / p) * ((K * p) / (K * p * s₂))) s₂ at hd
  rw [hd.deriv]
  field_simp

/-! ### 2. Derivative and Invariant Transformations in Canonical Coordinates $(s_2, r_2)$ -/

private lemma hasDerivAt_mul_rpow {K p s₂ : ℝ} (q : ℝ) (hs : 0 < K * p * s₂) :
    HasDerivAt (fun s ↦ (K * p * s) ^ q) (q * (K * p) * (K * p * s₂) ^ (q - 1)) s₂ := by
  have hlin : HasDerivAt (fun s ↦ K * p * s) (K * p) s₂ := by
    simpa using (hasDerivAt_id s₂).const_mul (K * p)
  have hd := hlin.rpow_const (p := q) (Or.inl hs.ne')
  convert hd using 1
  ring

private lemma hasDerivAt_uFromCanonical2 {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    HasDerivAt (uFromCanonical2 K p r₂)
      (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
        r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) s₂ := by
  have hpow := hasDerivAt_mul_rpow (1 / (K * p)) hs
  have h_coeff : (1 / (K * p)) * (K * p) * (K * p * s₂) ^ (1 / (K * p) - 1) =
      (K * p * s₂) ^ (1 / (K * p) - 1) := by
    field_simp
  rw [h_coeff] at hpow
  exact hr₂.hasDerivAt.mul hpow

/-- Derivative of $u(s_2) = r_2(s_2)(Kp s_2)^{1/(Kp)}$ with respect to $s_2$:
$\frac{\mathrm{d}u}{\mathrm{d}s_2} = r_2'(s_2)(Kp s_2)^{1/(Kp)} +
r_2(s_2)(Kp s_2)^{1/(Kp) - 1}$. -/
theorem deriv_uFromCanonical2 {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    deriv (uFromCanonical2 K p r₂) s₂ =
      deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
        r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1) :=
  (hasDerivAt_uFromCanonical2 hr₂ hK hp hs).deriv

/-- Canonical-coordinate expression
$u_z(s_2) = -\frac{1}{K}\left(r_2'(s_2)(Kp s_2)^{1/(Kp) + 1} + r_2(s_2)(Kp s_2)^{1/(Kp)}\right)$
for the first spatial derivative $\frac{\mathrm{d}u}{\mathrm{d}z}$ in terms of $(s_2, r_2)$. -/
noncomputable def uzFromCanonical2 (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) : ℝ :=
  -(1 / K) *
    (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
      r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)))

theorem uzFromCanonical2_def (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) :
    uzFromCanonical2 K p r₂ s₂ =
      -(1 / K) *
        (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))) := by rfl

private lemma hasDerivAt_uFromCanonical2_comp_canonicalS2 {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂ : DifferentiableAt ℝ r₂ (canonicalS2 K p z)) (hK : K ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))
      (uzFromCanonical2 K p r₂ (canonicalS2 K p z)) z := by
  let s₂ := canonicalS2 K p z
  have hs : 0 < K * p * s₂ := mul_canonicalS2_pos z hK hp
  have hcomp : HasDerivAt (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))
      ((deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
        r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) * (-p * s₂)) z :=
    (hasDerivAt_uFromCanonical2 hr₂ hK hp hs).comp z (hasDerivAt_canonicalS2 K p z)
  have h_pow1 :
      (K * p * s₂) ^ (1 / (K * p) + 1) = (K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂) := by
    rw [Real.rpow_add hs, Real.rpow_one]
  have h_pow2 :
      (K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂) = (K * p * s₂) ^ (1 / (K * p)) := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  have h_alg :
      (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) * (-p * s₂) =
        uzFromCanonical2 K p r₂ s₂ := by
    rw [uzFromCanonical2_def, h_pow1]
    calc
      (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) * (-p * s₂)
          = -(1 / K) * (deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
              r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂))) := by
            field_simp
      _ = -(1 / K) * (deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
              r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))) := by
            rw [h_pow2]
  rw [h_alg] at hcomp
  exact hcomp

/-- Chain-rule transformation of the first derivative $u_z = \frac{\mathrm{d}u}{\mathrm{d}z}$ under
$u(z) = r_2(s_2(z))(Kp s_2(z))^{1/(Kp)}$:
$u_z = -\frac{1}{K}\left(r_2'(s_2)(Kp s_2)^{1/(Kp) + 1} + r_2(s_2)(Kp s_2)^{1/(Kp)}\right)$. -/
theorem deriv_uFromCanonical2_comp_canonicalS2 {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂ : DifferentiableAt ℝ r₂ (canonicalS2 K p z)) (hK : K ≠ 0) (hp : p ≠ 0) :
    deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z =
      uzFromCanonical2 K p r₂ (canonicalS2 K p z) :=
  (hasDerivAt_uFromCanonical2_comp_canonicalS2 z hr₂ hK hp).deriv

private lemma hasDerivAt_uzFromCanonical2 {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    HasDerivAt (uzFromCanonical2 K p r₂)
      (-(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1))) s₂ := by
  have hpow1 := hasDerivAt_mul_rpow (1 / (K * p) + 1) hs
  have h_c1 : (1 / (K * p) + 1) * (K * p) * (K * p * s₂) ^ (1 / (K * p) + 1 - 1) =
      (1 + K * p) * (K * p * s₂) ^ (1 / (K * p)) := by
    rw [add_sub_cancel_right]
    field_simp
  rw [h_c1] at hpow1
  have hterm1 := hdr₂.hasDerivAt.mul hpow1
  have hpow2 := hasDerivAt_mul_rpow (1 / (K * p)) hs
  have h_c2 : (1 / (K * p)) * (K * p) * (K * p * s₂) ^ (1 / (K * p) - 1) =
      (K * p * s₂) ^ (1 / (K * p) - 1) := by
    field_simp
  rw [h_c2] at hpow2
  have hterm2 := hr₂.hasDerivAt.mul hpow2
  have hsum := (hterm1.add hterm2).const_mul (-(1 / K))
  have h_fn :
      (fun x ↦ -(1 / K) *
        (deriv r₂ x * (K * p * x) ^ (1 / (K * p) + 1) +
          r₂ x * (K * p * x) ^ (1 / (K * p)))) = uzFromCanonical2 K p r₂ := by
    ext x
    rw [uzFromCanonical2_def]
  have h_val :
      -(1 / K) *
        ((deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
            deriv r₂ s₂ * ((1 + K * p) * (K * p * s₂) ^ (1 / (K * p)))) +
          (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
            r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1))) =
      -(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) := by ring
  change HasDerivAt
    (fun x ↦ -(1 / K) *
      (deriv r₂ x * (K * p * x) ^ (1 / (K * p) + 1) +
        r₂ x * (K * p * x) ^ (1 / (K * p)))) _ s₂ at hsum
  rw [h_fn, h_val] at hsum
  exact hsum

/-- Derivative of $u_z(s_2)$ with respect to $s_2$:
$\frac{\mathrm{d}u_z}{\mathrm{d}s_2} = -\frac{1}{K}\left(r_2''(s_2)(Kp s_2)^{1/(Kp) + 1} +
(2 + Kp)r_2'(s_2)(Kp s_2)^{1/(Kp)} + r_2(s_2)(Kp s_2)^{1/(Kp) - 1}\right)$. -/
theorem deriv_uzFromCanonical2 {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    deriv (uzFromCanonical2 K p r₂) s₂ =
      -(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) :=
  (hasDerivAt_uzFromCanonical2 hr₂ hdr₂ hK hp hs).deriv

/-- Canonical-coordinate expression
$u_{zz}(s_2) = \frac{1}{K^2}\left(r_2''(s_2)(Kp s_2)^{1/(Kp) + 2} +
(2 + Kp)r_2'(s_2)(Kp s_2)^{1/(Kp) + 1} + r_2(s_2)(Kp s_2)^{1/(Kp)}\right)$
for the second spatial derivative $\frac{\mathrm{d}^2 u}{\mathrm{d}z^2}$ in terms of
$(s_2, r_2)$. -/
noncomputable def uzzFromCanonical2 (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) : ℝ :=
  (1 / K ^ 2) *
    (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 2) +
      (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
      r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)))

theorem uzzFromCanonical2_def (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) :
    uzzFromCanonical2 K p r₂ s₂ =
      (1 / K ^ 2) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 2) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))) := by rfl

/-- Chain-rule transformation of the second derivative
$u_{zz} = \frac{\mathrm{d}^2 u}{\mathrm{d}z^2}$ under $u(z) = r_2(s_2(z))(Kp s_2(z))^{1/(Kp)}$. -/
theorem deriv2_uFromCanonical2_comp_canonicalS2 {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂ : Differentiable ℝ r₂)
    (hdr₂ : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z))
    (hK : K ≠ 0) (hp : p ≠ 0) :
    deriv (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))) z =
      uzzFromCanonical2 K p r₂ (canonicalS2 K p z) := by
  have h1 : deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) =
      fun z' ↦ uzFromCanonical2 K p r₂ (canonicalS2 K p z') := by
    ext z'
    exact deriv_uFromCanonical2_comp_canonicalS2 z' (hr₂ (canonicalS2 K p z')) hK hp
  rw [h1]
  let s₂ := canonicalS2 K p z
  have hs : 0 < K * p * s₂ := mul_canonicalS2_pos z hK hp
  have hcomp := (hasDerivAt_uzFromCanonical2 (hr₂ s₂) hdr₂ hK hp hs).comp z
    (hasDerivAt_canonicalS2 K p z)
  change HasDerivAt (fun z' ↦ uzFromCanonical2 K p r₂ (canonicalS2 K p z')) _ z at hcomp
  rw [hcomp.deriv, uzzFromCanonical2_def]
  have h_pow2 : (K * p * s₂) ^ (1 / (K * p) + 2) =
      (K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂) := by
    have h_add : 1 / (K * p) + 2 = (1 / (K * p) + 1) + 1 := by ring
    rw [h_add, Real.rpow_add hs, Real.rpow_one]
  have h_pow1 : (K * p * s₂) ^ (1 / (K * p) + 1) =
      (K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂) := by
    rw [Real.rpow_add hs, Real.rpow_one]
  have h_pow0 : (K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂) =
      (K * p * s₂) ^ (1 / (K * p)) := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  rw [h_pow2]
  nth_rw 3 [h_pow1]
  calc
    -(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) * (-p * s₂)
        = (1 / K ^ 2) *
          (deriv (deriv r₂) s₂ * ((K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂)) +
            (2 + K * p) * deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
            r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂))) := by
          field_simp
    _ = (1 / K ^ 2) *
          (deriv (deriv r₂) s₂ * ((K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂)) +
            (2 + K * p) * deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
            r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))) := by
          rw [h_pow0]

/-- In canonical coordinates $(s_2, r_2)$, the left-hand side
$u_{zz} + \frac{2 + Kp}{K}u_z + \frac{1 + Kp}{K^2}u$ of the autonomous ODE class simplifies to
$\frac{1}{K^2}r_2''(s_2)(Kp s_2)^{1/(Kp) + 2}$. -/
theorem autonomousClassLHS_uFromCanonical2 (K p : ℝ) (r₂ : ℝ → ℝ) (s₂ : ℝ) :
    autonomousClassLHS K p (uFromCanonical2 K p r₂ s₂)
      (uzFromCanonical2 K p r₂ s₂) (uzzFromCanonical2 K p r₂ s₂) =
      (1 / K ^ 2) * deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 2) := by
  rw [autonomousClassLHS_def, uFromCanonical2_def, uzFromCanonical2_def, uzzFromCanonical2_def]
  ring

/-- In canonical coordinates $(s_2, r_2)$, the power $u(s_2)^{2Kp + 1}$ factors as
$r_2(s_2)^{2Kp + 1} (Kp s_2)^{1/(Kp) + 2}$ for $r_2(s_2) \ge 0$, $Kp s_2 > 0$, $K \neq 0$, and
$p \neq 0$. -/
theorem uFromCanonical2_rpow_two_mul_add_one {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : 0 ≤ r₂ s₂) (hs : 0 < K * p * s₂) (hK : K ≠ 0) (hp : p ≠ 0) :
    (uFromCanonical2 K p r₂ s₂) ^ (2 * K * p + 1) =
      (r₂ s₂) ^ (2 * K * p + 1) * (K * p * s₂) ^ (1 / (K * p) + 2) := by
  rw [uFromCanonical2_def, Real.mul_rpow hr₂ (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le]
  congr 2
  field_simp
  ring

/-- Canonical-coordinate expression
$v(r_2, r_2') = -\frac{1}{K r_2^{Kp + 1}} \frac{\mathrm{d}r_2}{\mathrm{d}s_2}$ for the first-order
differential invariant $r_1 = v$. -/
noncomputable def canonicalV (K p r₂ dr₂ : ℝ) : ℝ :=
  -(1 / (K * r₂ ^ (K * p + 1))) * dr₂

theorem canonicalV_def (K p r₂ dr₂ : ℝ) :
    canonicalV K p r₂ dr₂ = -(1 / (K * r₂ ^ (K * p + 1))) * dr₂ := by rfl

/-- Canonical-coordinate expression
$w(r_2, r_2'') = \frac{1}{K^2 r_2^{2Kp + 1}} \frac{\mathrm{d}^2 r_2}{\mathrm{d}s_2^2}$ for the
second-order differential invariant $w$. -/
noncomputable def canonicalW (K p r₂ d2r₂ : ℝ) : ℝ :=
  (1 / (K ^ 2 * r₂ ^ (2 * K * p + 1))) * d2r₂

theorem canonicalW_def (K p r₂ d2r₂ : ℝ) :
    canonicalW K p r₂ d2r₂ = (1 / (K ^ 2 * r₂ ^ (2 * K * p + 1))) * d2r₂ := by rfl

/-- Inversion of `canonicalV`: $\frac{\mathrm{d}r_2}{\mathrm{d}s_2} = -v K r_2^{Kp + 1}$ for
$K \neq 0$ and $r_2 > 0$. -/
theorem eq_neg_canonicalV_mul {K p r₂ dr₂ : ℝ} (hK : K ≠ 0) (hr₂ : 0 < r₂) :
    dr₂ = -canonicalV K p r₂ dr₂ * K * r₂ ^ (K * p + 1) := by
  have hrpow : r₂ ^ (K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hr₂ (K * p + 1)).ne'
  rw [canonicalV_def]
  field_simp

/-- Inversion of `canonicalW`: $\frac{\mathrm{d}^2 r_2}{\mathrm{d}s_2^2} = K^2 r_2^{2Kp + 1} w$ for
$K \neq 0$ and $r_2 > 0$. -/
theorem eq_mul_canonicalW {K p r₂ d2r₂ : ℝ} (hK : K ≠ 0) (hr₂ : 0 < r₂) :
    d2r₂ = K ^ 2 * r₂ ^ (2 * K * p + 1) * canonicalW K p r₂ d2r₂ := by
  have hrpow : r₂ ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hr₂ (2 * K * p + 1)).ne'
  rw [canonicalW_def]
  field_simp

/-- In canonical coordinates $(s_2, r_2)$, the first-order differential invariant $r_1(u, u_z)$
equals $v = -\frac{1}{K r_2(s_2)^{Kp + 1}} r_2'(s_2)$ for $r_2(s_2) > 0$, $Kp s_2 > 0$,
$K \neq 0$, and $p \neq 0$. -/
theorem invariantR1_uFromCanonical2_eq_canonicalV {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : 0 < r₂ s₂) (hs : 0 < K * p * s₂) (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantR1 K p (uFromCanonical2 K p r₂ s₂) (uzFromCanonical2 K p r₂ s₂) =
      canonicalV K p (r₂ s₂) (deriv r₂ s₂) := by
  let q := K * p * s₂
  have hq_pos : 0 < q := hs
  have hr₂_ne : r₂ s₂ ≠ 0 := hr₂.ne'
  have hq_pow_ne : q ^ (1 / (K * p)) ≠ 0 := (Real.rpow_pos_of_pos hq_pos (1 / (K * p))).ne'
  have hr₂_pow_ne : (r₂ s₂) ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hr₂ (K * p)).ne'
  have h_u_pow : (uFromCanonical2 K p r₂ s₂) ^ (K * p) = (r₂ s₂) ^ (K * p) * q := by
    rw [uFromCanonical2_def, Real.mul_rpow hr₂.le (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le]
    have h_cancel : 1 / (K * p) * (K * p) = 1 := one_div_mul_cancel (mul_ne_zero hK hp)
    rw [h_cancel, Real.rpow_one]
  have h_q_add : q ^ (1 / (K * p) + 1) = q ^ (1 / (K * p)) * q := by
    rw [Real.rpow_add hq_pos, Real.rpow_one]
  have h_r2_add : (r₂ s₂) ^ (K * p + 1) = (r₂ s₂) ^ (K * p) * r₂ s₂ := by
    rw [Real.rpow_add hr₂, Real.rpow_one]
  rw [invariantR1_def, canonicalV_def, h_u_pow, h_r2_add]
  rw [uFromCanonical2_def, uzFromCanonical2_def]
  change (1 / (r₂ s₂ ^ (K * p) * q)) *
      (-(1 / K) * (deriv r₂ s₂ * q ^ (1 / (K * p) + 1) + r₂ s₂ * q ^ (1 / (K * p))) /
        (r₂ s₂ * q ^ (1 / (K * p))) + 1 / K) =
    -(1 / (K * (r₂ s₂ ^ (K * p) * r₂ s₂))) * deriv r₂ s₂
  rw [h_q_add]
  have hq_ne : q ≠ 0 := hq_pos.ne'
  field_simp
  ring

/-- Along the composed curve $u(z) = r_2(s_2(z))(Kp s_2(z))^{1/(Kp)}$, the first-order invariant
$r_1(u(z), u'(z))$ equals $v(r_2(s_2(z)), r_2'(s_2(z)))$. -/
theorem invariantR1_uFromCanonical2_comp_canonicalS2 {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂ : DifferentiableAt ℝ r₂ (canonicalS2 K p z))
    (hr₂_pos : 0 < r₂ (canonicalS2 K p z)) (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantR1 K p (uFromCanonical2 K p r₂ (canonicalS2 K p z))
      (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z) =
      canonicalV K p (r₂ (canonicalS2 K p z)) (deriv r₂ (canonicalS2 K p z)) := by
  rw [deriv_uFromCanonical2_comp_canonicalS2 z hr₂ hK hp]
  exact invariantR1_uFromCanonical2_eq_canonicalV hr₂_pos (mul_canonicalS2_pos z hK hp) hK hp

/-- In canonical coordinates $(s_2, r_2)$, the second-order differential invariant
$w(u, u_z, u_{zz})$ equals $\frac{1}{K^2 r_2(s_2)^{2Kp + 1}} r_2''(s_2)$ for $r_2(s_2) > 0$,
$Kp s_2 > 0$, $K \neq 0$, and $p \neq 0$. -/
theorem invariantW_uFromCanonical2_eq_canonicalW {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : 0 < r₂ s₂) (hs : 0 < K * p * s₂) (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantW K p (uFromCanonical2 K p r₂ s₂)
      (uzFromCanonical2 K p r₂ s₂) (uzzFromCanonical2 K p r₂ s₂) =
      canonicalW K p (r₂ s₂) (deriv (deriv r₂) s₂) := by
  have hrpow_r2 : (r₂ s₂) ^ (2 * K * p + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hr₂ (2 * K * p + 1)).ne'
  have hrpow_q : (K * p * s₂) ^ (1 / (K * p) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hs (1 / (K * p) + 2)).ne'
  rw [invariantW_eq_div_autonomousClassLHS, autonomousClassLHS_uFromCanonical2,
    uFromCanonical2_rpow_two_mul_add_one hr₂.le hs hK hp, canonicalW_def]
  field_simp

/-- Along the composed curve $u(z) = r_2(s_2(z))(Kp s_2(z))^{1/(Kp)}$, the second-order invariant
$w(u(z), u'(z), u''(z))$ equals $w(r_2(s_2(z)), r_2''(s_2(z)))$. -/
theorem invariantW_uFromCanonical2_comp_canonicalS2 {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂ : Differentiable ℝ r₂)
    (hdr₂ : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z))
    (hr₂_pos : 0 < r₂ (canonicalS2 K p z)) (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantW K p (uFromCanonical2 K p r₂ (canonicalS2 K p z))
      (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z)
      (deriv (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))) z) =
      canonicalW K p (r₂ (canonicalS2 K p z)) (deriv (deriv r₂) (canonicalS2 K p z)) := by
  rw [deriv_uFromCanonical2_comp_canonicalS2 z (hr₂ (canonicalS2 K p z)) hK hp,
    deriv2_uFromCanonical2_comp_canonicalS2 z hr₂ hdr₂ hK hp]
  exact invariantW_uFromCanonical2_eq_canonicalW hr₂_pos (mul_canonicalS2_pos z hK hp) hK hp

private lemma hasDerivAt_canonicalV_comp (K p : ℝ) {s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hr₂_pos : 0 < r₂ s₂) :
    HasDerivAt (fun s ↦ canonicalV K p (r₂ s) (deriv r₂ s))
      (-(1 / K) *
        ((-(K * p + 1) * ((r₂ s₂) ^ (K * p + 1))⁻¹ * (r₂ s₂)⁻¹ * deriv r₂ s₂) *
          deriv r₂ s₂ +
        ((r₂ s₂) ^ (K * p + 1))⁻¹ * deriv (deriv r₂) s₂)) s₂ := by
  have hrpow_ne : (r₂ s₂) ^ (K * p + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hr₂_pos (K * p + 1)).ne'
  have hpow := (hr₂.hasDerivAt.rpow_const (p := K * p + 1) (Or.inl hr₂_pos.ne')).inv hrpow_ne
  change HasDerivAt (fun s ↦ ((r₂ s) ^ (K * p + 1))⁻¹)
    (-(deriv r₂ s₂ * (K * p + 1) * (r₂ s₂) ^ (K * p + 1 - 1)) /
      ((r₂ s₂) ^ (K * p + 1)) ^ 2) s₂ at hpow
  have h_pow_alg :
      -(deriv r₂ s₂ * (K * p + 1) * (r₂ s₂) ^ (K * p + 1 - 1)) /
          ((r₂ s₂) ^ (K * p + 1)) ^ 2 =
        -(K * p + 1) * ((r₂ s₂) ^ (K * p + 1))⁻¹ * (r₂ s₂)⁻¹ * deriv r₂ s₂ := by
    rw [add_sub_cancel_right]
    have h_add : (r₂ s₂) ^ (K * p + 1) = (r₂ s₂) ^ (K * p) * r₂ s₂ := by
      rw [Real.rpow_add hr₂_pos, Real.rpow_one]
    have hr2_ne : r₂ s₂ ≠ 0 := hr₂_pos.ne'
    have hrpow_kp : (r₂ s₂) ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hr₂_pos (K * p)).ne'
    rw [h_add]
    field_simp
  rw [h_pow_alg] at hpow
  have hprod := (hpow.mul hdr₂.hasDerivAt).const_mul (-(1 / K))
  have h_fn :
      (fun x ↦ -(1 / K) * (((r₂ x) ^ (K * p + 1))⁻¹ * deriv r₂ x)) =
        fun s ↦ canonicalV K p (r₂ s) (deriv r₂ s) := by
    ext s
    rw [canonicalV_def]
    ring
  change HasDerivAt (fun x ↦ -(1 / K) * (((r₂ x) ^ (K * p + 1))⁻¹ * deriv r₂ x)) _ s₂ at hprod
  rw [h_fn] at hprod
  exact hprod

/-- Second derivative identity
$\frac{\mathrm{d}^2 r_2}{\mathrm{d}s_2^2} =
-\frac{\mathrm{d}v}{\mathrm{d}s_2} K r_2^{Kp + 1} -
v K (Kp + 1) r_2^{Kp} \frac{\mathrm{d}r_2}{\mathrm{d}s_2}$
in canonical coordinates $(s_2, r_2)$. -/
theorem deriv2_r2_eq_canonicalV {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hr₂_pos : 0 < r₂ s₂) (hK : K ≠ 0) :
    deriv (deriv r₂) s₂ =
      -deriv (fun s ↦ canonicalV K p (r₂ s) (deriv r₂ s)) s₂ * K * (r₂ s₂) ^ (K * p + 1) -
        canonicalV K p (r₂ s₂) (deriv r₂ s₂) * K * (K * p + 1) * (r₂ s₂) ^ (K * p) *
          deriv r₂ s₂ := by
  have hd := (hasDerivAt_canonicalV_comp K p hr₂ hdr₂ hr₂_pos).deriv
  rw [hd, canonicalV_def]
  have hr2_ne : r₂ s₂ ≠ 0 := hr₂_pos.ne'
  have hrpow_kp : (r₂ s₂) ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hr₂_pos (K * p)).ne'
  have h_add : (r₂ s₂) ^ (K * p + 1) = (r₂ s₂) ^ (K * p) * r₂ s₂ := by
    rw [Real.rpow_add hr₂_pos, Real.rpow_one]
  rw [h_add]
  field_simp
  ring

/-- Fundamental compatibility equation
$w = (Kp + 1)v^2 - \frac{1}{K r_2^{Kp}} \frac{\mathrm{d}v}{\mathrm{d}s_2}$ linking the
second-order invariant $w$ and the first-order invariant $v$ in canonical coordinates
$(s_2, r_2)$. -/
theorem canonicalW_eq_canonicalV_sub_deriv {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hr₂_pos : 0 < r₂ s₂) (hK : K ≠ 0) :
    canonicalW K p (r₂ s₂) (deriv (deriv r₂) s₂) =
      (K * p + 1) * (canonicalV K p (r₂ s₂) (deriv r₂ s₂)) ^ 2 -
        (1 / (K * (r₂ s₂) ^ (K * p))) *
          deriv (fun s ↦ canonicalV K p (r₂ s) (deriv r₂ s)) s₂ := by
  have hd := (hasDerivAt_canonicalV_comp K p hr₂ hdr₂ hr₂_pos).deriv
  rw [hd, canonicalW_def, canonicalV_def]
  have hr2_ne : r₂ s₂ ≠ 0 := hr₂_pos.ne'
  have hrpow_kp : (r₂ s₂) ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hr₂_pos (K * p)).ne'
  have h_add1 : (r₂ s₂) ^ (K * p + 1) = (r₂ s₂) ^ (K * p) * r₂ s₂ := by
    rw [Real.rpow_add hr₂_pos, Real.rpow_one]
  have h_add2 : (r₂ s₂) ^ (2 * K * p + 1) = (r₂ s₂) ^ (K * p) * ((r₂ s₂) ^ (K * p) * r₂ s₂) := by
    have h2 : 2 * K * p + 1 = K * p + (K * p + 1) := by ring
    rw [h2, Real.rpow_add hr₂_pos, h_add1]
  rw [h_add1, h_add2]
  field_simp
  ring

end Papers.arxiv_2310_08296
