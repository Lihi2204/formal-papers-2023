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

public import Papers.arxiv_2310_08296.JetProlongations

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differential Invariants of the Two-Dimensional Lie Algebra $\mathrm{Span}\{X_z, X_G\}$

This module formalizes the zeroth-, first-, and second-order differential invariants
$r_2(z, u)$, $r_1(u, u_z) = v(u, u_z)$, and $w(u, u_z, u_{zz})$ of the generalised generator
$X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$ and the translation generator
$X_z = \partial_z$ from Section 3.1 (`eq:r_1`) and Supplementary Material Section 1
(`eq:r_eq`–`eq:w_sol`, lines 485–522) of Borgqvist, Ohlsson, Zhou, and Baker
(`arXiv:2310.08296v2`).

## Main declarations

* `Papers.«arxiv-2310.08296».invariantR2`, `Papers.«arxiv-2310.08296».invariantR1`,
  `Papers.«arxiv-2310.08296».invariantW`: differential invariants $r_2$, $r_1 = v$, and $w$.
* `Papers.«arxiv-2310.08296».deriv_invariantR2_comp_eq_zero_iff`,
  `Papers.«arxiv-2310.08296».deriv_invariantR1_comp_eq_zero_iff`,
  `Papers.«arxiv-2310.08296».deriv_invariantW_comp_eq_zero_iff`: verification that $r_2$, $r_1$,
  and $w$ are first integrals of the characteristic ODEs `eq:r_eq`, `eq:v_eq`, and `eq:w_eq`.
* `Papers.«arxiv-2310.08296».div_eq_invariantR1_mul_rpow_sub`,
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_subst`,
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_paperDisplay_ne`: characteristic
  substitution identity `eq:v_subs`, repaired slope identity for `eq:w_eq_new` (with $-2p/K$), and
  concrete counterexample to the printed $-2p^2/K$ term.
* `Papers.«arxiv-2310.08296».generalisedGenerator_act_invariantR2`,
  `Papers.«arxiv-2310.08296».translationGenerator_act_invariantR2`,
  `Papers.«arxiv-2310.08296».prolongation1_translationGenerator_invariantR1`,
  `Papers.«arxiv-2310.08296».prolongation1_generalisedGenerator_invariantR1`,
  `Papers.«arxiv-2310.08296».prolongation2_translationGenerator_invariantW`,
  `Papers.«arxiv-2310.08296».prolongation2_generalisedGenerator_invariantW`: invariance of
  $r_2$, $r_1$, and $w$ under $X_z$ and $X_G$.

## Source correspondence

* Section 3.1, Eq. `eq:r_1`: `Papers.«arxiv-2310.08296».invariantR1`.
* Supplementary Material Section 1, Eqs. `eq:r_eq`–`eq:w_sol`:
  `Papers.«arxiv-2310.08296».invariantR2`, `Papers.«arxiv-2310.08296».invariantR1`,
  `Papers.«arxiv-2310.08296».invariantW`,
  `Papers.«arxiv-2310.08296».deriv_invariantR2_comp_eq_zero_iff`,
  `Papers.«arxiv-2310.08296».deriv_invariantR1_comp_eq_zero_iff`,
  `Papers.«arxiv-2310.08296».deriv_invariantW_comp_eq_zero_iff`,
  `Papers.«arxiv-2310.08296».div_eq_invariantR1_mul_rpow_sub`,
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_subst`,
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_paperDisplay_ne`,
  `Papers.«arxiv-2310.08296».generalisedGenerator_act_invariantR2`,
  `Papers.«arxiv-2310.08296».prolongation1_generalisedGenerator_invariantR1`,
  `Papers.«arxiv-2310.08296».prolongation2_generalisedGenerator_invariantW`.

## Formalization notes

* Supplementary Material Section 1 Eq. `eq:w_eq_new` (line 515) prints $-2p^2 / K$ in place of
  $-2p / K$ when substituting `eq:v_subs` into `eq:w_eq` (refuted in
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_paperDisplay_ne`; corrected in
  `Papers.«arxiv-2310.08296».characteristic_slope_uzz_subst`).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### Zeroth-, First-, and Second-Order Differential Invariants -/

/-- The zeroth-order invariant $r_2(z, u) = u \exp(z / K)$ of the generalised generator $X_G$. -/
noncomputable def invariantR2 (K z u : ℝ) : ℝ :=
  u * Real.exp (z / K)

theorem invariantR2_def (K z u : ℝ) :
    invariantR2 K z u = u * Real.exp (z / K) := by rfl

@[simp, grind =]
theorem invariantR2_zero_right (K z : ℝ) : invariantR2 K z 0 = 0 := by
  simp [invariantR2_def]

@[simp, grind =]
theorem invariantR2_zero_left (K u : ℝ) : invariantR2 K 0 u = u := by
  simp [invariantR2_def]

/-- The first-order differential invariant
$r_1(u, u_z) = v(u, u_z) = \frac{1}{u^{Kp}}\left(\frac{u_z}{u} + \frac{1}{K}\right)$
of the 2D Lie algebra $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
noncomputable def invariantR1 (K p u uz : ℝ) : ℝ :=
  (1 / u ^ (K * p)) * (uz / u + 1 / K)

theorem invariantR1_def (K p u uz : ℝ) :
    invariantR1 K p u uz = (1 / u ^ (K * p)) * (uz / u + 1 / K) := by rfl

/-- The second-order differential invariant
$w(u, u_z, u_{zz}) = \frac{1}{u^{2Kp + 1}}\left(u_{zz} + \frac{2 + Kp}{K}u_z +
\frac{1 + Kp}{K^2}u\right)$ of the 2D Lie algebra $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
noncomputable def invariantW (K p u uz uzz : ℝ) : ℝ :=
  (1 / u ^ (2 * K * p + 1)) * (uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u)

theorem invariantW_def (K p u uz uzz : ℝ) :
    invariantW K p u uz uzz =
      (1 / u ^ (2 * K * p + 1)) *
        (uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u) := by rfl

/-! ### Joint Differentiability and First-Integral Characteristic ODEs -/

private lemma hasDerivAt_inv_rpow {u : ℝ} (hu : 0 < u) (q : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ 1 / u' ^ q) (-q * (1 / u ^ q) * (1 / u)) u := by
  have hrpow : u ^ q ≠ 0 := (Real.rpow_pos_of_pos hu q).ne'
  have hd : HasDerivAt (fun u' : ℝ ↦ (u' ^ q)⁻¹) (-(q * u ^ (q - 1)) / (u ^ q) ^ 2) u :=
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).inv hrpow
  have h_alg : -(q * u ^ (q - 1)) / (u ^ q) ^ 2 = -q * (1 / u ^ q) * (1 / u) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
    field_simp
  simpa [one_div, h_alg] using hd

/-- Joint differentiability of `(z, u) ↦ invariantR2 K z u` on $\mathbb{R}^2$. -/
theorem differentiableAt_invariantR2 (K z u : ℝ) :
    DifferentiableAt ℝ (Function.uncurry (invariantR2 K)) (z, u) := by
  have hfn : Function.uncurry (invariantR2 K) =
      fun q : ℝ × ℝ ↦ q.2 * Real.exp (q.1 / K) := by
    ext q; simp [Function.uncurry, invariantR2_def]
  rw [hfn]
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1) (z, u) := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2) (z, u) := differentiableAt_snd
  have hexp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (q.1 / K)) (z, u) := by
    change DifferentiableAt ℝ
      ((fun z' : ℝ ↦ Real.exp (z' / K)) ∘ (fun q : ℝ × ℝ ↦ q.1)) (z, u)
    exact ((hasDerivAt_id z).div_const K).exp.differentiableAt.comp (z, u) differentiableAt_fst
  exact h2.mul hexp

/-- Joint differentiability of `(z, u, uz) ↦ invariantR1 K p u uz` at points with $u > 0$. -/
theorem differentiableAt_invariantR1 {K p z u uz : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ invariantR1 K p q.2.1 q.2.2) (z, u, uz) := by
  have hfn : (fun q : ℝ × ℝ × ℝ ↦ invariantR1 K p q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ (1 / q.2.1 ^ (K * p)) * (q.2.2 * (q.2.1)⁻¹ + 1 / K) := by
    ext q; simp only [invariantR1_def, div_eq_mul_inv]
  rw [hfn]
  have h_u : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (z, u, uz) :=
    differentiableAt_fst.comp (z, u, uz) differentiableAt_snd
  have h_uz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (z, u, uz) :=
    differentiableAt_snd.comp (z, u, uz) differentiableAt_snd
  have h_inv_rpow : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ 1 / q.2.1 ^ (K * p)) (z, u, uz) := by
    change DifferentiableAt ℝ
      ((fun u' : ℝ ↦ 1 / u' ^ (K * p)) ∘ (fun q : ℝ × ℝ × ℝ ↦ q.2.1)) (z, u, uz)
    exact (hasDerivAt_inv_rpow hu (K * p)).differentiableAt.comp (z, u, uz) h_u
  have h_inv_u : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ (q.2.1)⁻¹) (z, u, uz) := by
    change DifferentiableAt ℝ (Inv.inv ∘ (fun q : ℝ × ℝ × ℝ ↦ q.2.1)) (z, u, uz)
    exact ((hasDerivAt_id u).inv hu.ne').differentiableAt.comp (z, u, uz) h_u
  exact h_inv_rpow.mul ((h_uz.mul h_inv_u).add_const (1 / K))

/-- Joint differentiability of `(z, u, uz, uzz) ↦ invariantW K p u uz uzz` at points with $u > 0$.
-/
theorem differentiableAt_invariantW {K p z u uz uzz : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ invariantW K p q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz) := by
  have hfn : (fun q : ℝ × ℝ × ℝ × ℝ ↦ invariantW K p q.2.1 q.2.2.1 q.2.2.2) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        (1 / q.2.1 ^ (2 * K * p + 1)) *
          (q.2.2.2 + ((2 + K * p) / K) * q.2.2.1 + ((1 + K * p) / K ^ 2) * q.2.1) := by
    ext q; rw [invariantW_def]
  rw [hfn]
  have h_u : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) (z, u, uz, uzz) :=
    differentiableAt_fst.comp (z, u, uz, uzz) differentiableAt_snd
  have h_uz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) (z, u, uz, uzz) :=
    differentiableAt_fst.comp (z, u, uz, uzz)
      (differentiableAt_snd.comp (z, u, uz, uzz) differentiableAt_snd)
  have h_uzz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) (z, u, uz, uzz) :=
    differentiableAt_snd.comp (z, u, uz, uzz)
      (differentiableAt_snd.comp (z, u, uz, uzz) differentiableAt_snd)
  have h_inv_rpow :
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ 1 / q.2.1 ^ (2 * K * p + 1)) (z, u, uz, uzz) := by
    change DifferentiableAt ℝ
      ((fun u' : ℝ ↦ 1 / u' ^ (2 * K * p + 1)) ∘ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1))
      (z, u, uz, uzz)
    exact (hasDerivAt_inv_rpow hu (2 * K * p + 1)).differentiableAt.comp (z, u, uz, uzz) h_u
  exact h_inv_rpow.mul ((h_uzz.add (h_uz.const_mul _)).add (h_u.const_mul _))

/-- The zeroth-order invariant $r_2(z, u(z)) = u(z)\exp(z / K)$ has zero derivative at $z$ if and
only if $u'(z) = -(1 / K) u(z)$, confirming Eq. `eq:r_eq`. -/
theorem deriv_invariantR2_comp_eq_zero_iff {K z : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u z) :
    deriv (fun z' ↦ invariantR2 K z' (u z')) z = 0 ↔
      deriv u z = -(1 / K) * u z := by
  have hexp : HasDerivAt (fun z' ↦ Real.exp (z' / K)) (Real.exp (z / K) * (1 / K)) z :=
    ((hasDerivAt_id z).div_const K).exp
  have hprod : HasDerivAt (fun z' ↦ invariantR2 K z' (u z'))
      (deriv u z * Real.exp (z / K) + u z * (Real.exp (z / K) * (1 / K))) z :=
    hu.hasDerivAt.mul hexp
  rw [hprod.deriv]
  have h_factor :
      deriv u z * Real.exp (z / K) + u z * (Real.exp (z / K) * (1 / K)) =
        (deriv u z + (1 / K) * u z) * Real.exp (z / K) := by ring
  rw [h_factor, mul_eq_zero, or_iff_left (Real.exp_ne_zero (z / K))]
  constructor <;> intro h <;> linarith

/-- The first-order invariant $r_1(u, u_z(u)) = \frac{1}{u^{Kp}}(\frac{u_z}{u} + \frac{1}{K})$
has zero $u$-derivative if and only if
$\frac{\mathrm{d}u_z}{\mathrm{d}u} = p + (1 + Kp)\frac{u_z}{u}$, confirming Eq. `eq:v_eq`. -/
theorem deriv_invariantR1_comp_eq_zero_iff {K p u : ℝ} {uzFn : ℝ → ℝ}
    (hK : K ≠ 0) (hu : 0 < u) (huz : DifferentiableAt ℝ uzFn u) :
    deriv (fun u' ↦ invariantR1 K p u' (uzFn u')) u = 0 ↔
      deriv uzFn u = p + (1 + K * p) * (uzFn u / u) := by
  have hrpow_ne : u ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu (K * p)).ne'
  have hu_ne : u ≠ 0 := hu.ne'
  have h1 := hasDerivAt_inv_rpow hu (K * p)
  have h2 : HasDerivAt (fun u' ↦ uzFn u' / u' + 1 / K)
      ((deriv uzFn u * u - uzFn u * 1) / u ^ 2) u := by
    simpa using (huz.hasDerivAt.div (hasDerivAt_id u) hu_ne).add_const (1 / K)
  have hprod : HasDerivAt (fun u' ↦ invariantR1 K p u' (uzFn u'))
      ((- (K * p) * (1 / u ^ (K * p)) * (1 / u)) * (uzFn u / u + 1 / K) +
        (1 / u ^ (K * p)) * ((deriv uzFn u * u - uzFn u * 1) / u ^ 2)) u := by
    have hp := h1.mul h2
    have hfn : ((fun u' : ℝ ↦ 1 / u' ^ (K * p)) * fun u' ↦ uzFn u' / u' + 1 / K) =
        (fun u' ↦ invariantR1 K p u' (uzFn u')) := by
      ext u'; exact (invariantR1_def K p u' (uzFn u')).symm
    rwa [hfn] at hp
  rw [hprod.deriv]
  have h_fac :
      (-(K * p) * (1 / u ^ (K * p)) * (1 / u)) * (uzFn u / u + 1 / K) +
          (1 / u ^ (K * p)) * ((deriv uzFn u * u - uzFn u * 1) / u ^ 2) =
        (1 / (u ^ (K * p) * u)) * (deriv uzFn u - (p + (1 + K * p) * (uzFn u / u))) := by
    field_simp
    ring
  rw [h_fac, mul_eq_zero, or_iff_right (one_div_ne_zero (mul_ne_zero hrpow_ne hu_ne)),
    sub_eq_zero]

/-- Along a characteristic curve satisfying `eq:v_eq`, the second-order invariant
$w(u, u_z(u), u_{zz}(u))$ has zero $u$-derivative if and only if
$\frac{\mathrm{d}u_{zz}}{\mathrm{d}u} = p^2 + p(2 + Kp)\frac{u_z}{u} + (2Kp + 1)\frac{u_{zz}}{u}$,
confirming Eq. `eq:w_eq`. -/
theorem deriv_invariantW_comp_eq_zero_iff {K p u : ℝ} {uzFn uzzFn : ℝ → ℝ}
    (hK : K ≠ 0) (hu : 0 < u) (huz : DifferentiableAt ℝ uzFn u)
    (huzz : DifferentiableAt ℝ uzzFn u)
    (huz_ode : deriv uzFn u = p + (1 + K * p) * (uzFn u / u)) :
    deriv (fun u' ↦ invariantW K p u' (uzFn u') (uzzFn u')) u = 0 ↔
      deriv uzzFn u =
        p ^ 2 + p * (2 + K * p) * (uzFn u / u) + (2 * K * p + 1) * (uzzFn u / u) := by
  have hrpow_ne : u ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu (2 * K * p + 1)).ne'
  have hu_ne : u ≠ 0 := hu.ne'
  have h1 := hasDerivAt_inv_rpow hu (2 * K * p + 1)
  have h2 : HasDerivAt
      (fun u' ↦ uzzFn u' + ((2 + K * p) / K) * uzFn u' + ((1 + K * p) / K ^ 2) * u')
      (deriv uzzFn u + ((2 + K * p) / K) * deriv uzFn u + ((1 + K * p) / K ^ 2) * 1) u :=
    (huzz.hasDerivAt.add (huz.hasDerivAt.const_mul _)).add
      ((hasDerivAt_id u).const_mul _)
  have hprod : HasDerivAt (fun u' ↦ invariantW K p u' (uzFn u') (uzzFn u'))
      ((-(2 * K * p + 1) * (1 / u ^ (2 * K * p + 1)) * (1 / u)) *
          (uzzFn u + ((2 + K * p) / K) * uzFn u + ((1 + K * p) / K ^ 2) * u) +
        (1 / u ^ (2 * K * p + 1)) *
          (deriv uzzFn u + ((2 + K * p) / K) * deriv uzFn u +
            ((1 + K * p) / K ^ 2) * 1)) u := by
    have hp := h1.mul h2
    have hfn :
        ((fun u' : ℝ ↦ 1 / u' ^ (2 * K * p + 1)) *
          fun u' ↦ uzzFn u' + ((2 + K * p) / K) * uzFn u' + ((1 + K * p) / K ^ 2) * u') =
          fun u' ↦ invariantW K p u' (uzFn u') (uzzFn u') := by
      ext u'; exact (invariantW_def K p u' (uzFn u') (uzzFn u')).symm
    rwa [hfn] at hp
  rw [hprod.deriv, huz_ode]
  have h_fac :
      (-(2 * K * p + 1) * (1 / u ^ (2 * K * p + 1)) * (1 / u)) *
            (uzzFn u + ((2 + K * p) / K) * uzFn u + ((1 + K * p) / K ^ 2) * u) +
          (1 / u ^ (2 * K * p + 1)) *
            (deriv uzzFn u + ((2 + K * p) / K) * (p + (1 + K * p) * (uzFn u / u)) +
              ((1 + K * p) / K ^ 2) * 1) =
        (1 / (u ^ (2 * K * p + 1))) *
          (deriv uzzFn u -
            (p ^ 2 + p * (2 + K * p) * (uzFn u / u) + (2 * K * p + 1) * (uzzFn u / u))) := by
    field_simp
    ring
  rw [h_fac, mul_eq_zero, or_iff_right (one_div_ne_zero hrpow_ne), sub_eq_zero]

/-- Characteristic substitution identity $\frac{u_z}{u} = r_1(u, u_z) u^{Kp} - \frac{1}{K}$ for
$u > 0$ (Eq. `eq:v_subs`). -/
theorem div_eq_invariantR1_mul_rpow_sub {K p u uz : ℝ} (hu : 0 < u) :
    uz / u = invariantR1 K p u uz * u ^ (K * p) - 1 / K := by
  have hrpow : u ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu (K * p)).ne'
  rw [invariantR1_def]
  field_simp
  ring

/-- Substitution of $\frac{u_z}{u} = v u^{Kp} - \frac{1}{K}$ into the second-order characteristic
slope $p^2 + p(2 + Kp)\frac{u_z}{u} + (2Kp + 1)\frac{u_{zz}}{u}$ yields
$-\frac{2p}{K} + p v (2 + Kp) u^{Kp} + (2Kp + 1)\frac{u_{zz}}{u}$. -/
theorem characteristic_slope_uzz_subst {K p u uz uzz : ℝ} (hK : K ≠ 0) :
    p ^ 2 + p * (2 + K * p) * (invariantR1 K p u uz * u ^ (K * p) - 1 / K) +
      (2 * K * p + 1) * (uzz / u) =
    -(2 * p) / K + p * invariantR1 K p u uz * (2 + K * p) * u ^ (K * p) +
      (2 * K * p + 1) * (uzz / u) := by
  field_simp
  ring

/-- Counterexample showing that at positive intended-domain parameters $K = 1, p = 2, u = 1,
u_z = 0, u_{zz} = 0$, the printed expression $-\frac{2p^2}{K} + p v(2 + Kp)u^{Kp} +
(2Kp + 1)\frac{u_{zz}}{u}$ (Eq. `eq:w_eq_new`) does not equal the substituted characteristic slope
(which has constant term $-2p / K$). -/
theorem characteristic_slope_uzz_paperDisplay_ne :
    let K : ℝ := 1
    let p : ℝ := 2
    let u : ℝ := 1
    let uz : ℝ := 0
    let uzz : ℝ := 0
    p ^ 2 + p * (2 + K * p) * (invariantR1 K p u uz * u ^ (K * p) - 1 / K) +
        (2 * K * p + 1) * (uzz / u) ≠
      -(2 * p ^ 2) / K + p * invariantR1 K p u uz * (2 + K * p) * u ^ (K * p) +
        (2 * K * p + 1) * (uzz / u) := by
  simp [invariantR1_def]
  norm_num

/-! ### Invariance Under $X_z$ and $X_G$ -/

private lemma deriv_invariantR2_z (K z u : ℝ) :
    deriv (fun z' ↦ invariantR2 K z' u) z = (1 / K) * invariantR2 K z u := by
  have hd : HasDerivAt (fun z' ↦ invariantR2 K z' u)
      (u * (Real.exp (z / K) * (1 / K))) z :=
    (((hasDerivAt_id z).div_const K).exp).const_mul u
  rw [hd.deriv, invariantR2_def]
  ring

private lemma deriv_invariantR2_u (K z u : ℝ) :
    deriv (fun u' ↦ invariantR2 K z u') u = Real.exp (z / K) := by
  have hd : HasDerivAt (fun u' ↦ invariantR2 K z u') (1 * Real.exp (z / K)) u :=
    (hasDerivAt_id u).mul_const (Real.exp (z / K))
  simpa using hd.deriv

/-- The zeroth-order invariant $r_2(z, u) = u \exp(z / K)$ is invariant under the generalised
symmetry generator $X_G$: $X_G(r_2) = 0$ for $K \neq 0$. -/
@[simp, grind =]
theorem generalisedGenerator_act_invariantR2 {K : ℝ} (p z u : ℝ) (hK : K ≠ 0) :
    planarAct (generalisedGenerator K p) (invariantR2 K) z u = 0 := by
  rw [planarAct_eq_coord_sum _ (differentiableAt_invariantR2 K z u),
    planarXi_generalisedGenerator, planarEta_generalisedGenerator,
    deriv_invariantR2_z, deriv_invariantR2_u, generalisedXi_def, generalisedEta_def,
    invariantR2_def]
  field_simp
  ring

/-- The action of the translation generator $X_z = \partial_z$ on the zeroth-order invariant
$r_2(z, u) = u \exp(z / K)$ satisfies $X_z(r_2) = \frac{1}{K} r_2$. -/
theorem translationGenerator_act_invariantR2 (K z u : ℝ) :
    planarAct translationGenerator (invariantR2 K) z u = (1 / K) * invariantR2 K z u := by
  rw [planarAct_translationGenerator (differentiableAt_invariantR2 K z u), deriv_invariantR2_z]

/-- The first-order invariant
$r_1(u, u_z) = \frac{1}{u^{Kp}}\left(\frac{u_z}{u} + \frac{1}{K}\right)$ is invariant under the
first prolongation $X_z^{(1)}$ of the translation generator $X_z$. -/
theorem prolongation1_translationGenerator_invariantR1 (K p z u uz : ℝ) :
    prolongation1 translationGenerator (fun _ u' uz' ↦ invariantR1 K p u' uz') z u uz = 0 := by
  simp

/-- The first-order differential invariant
$r_1(u, u_z) = \frac{1}{u^{Kp}}\left(\frac{u_z}{u} + \frac{1}{K}\right)$ is invariant under the
first prolongation $X_G^{(1)}$ of the generalised generator $X_G$ for $K \neq 0$ and $u > 0$. -/
@[simp]
theorem prolongation1_generalisedGenerator_invariantR1 {K u : ℝ} (p z uz : ℝ)
    (hK : K ≠ 0) (hu : 0 < u) :
    prolongation1 (generalisedGenerator K p)
      (fun _ u' uz' ↦ invariantR1 K p u' uz') z u uz = 0 := by
  have hrpow_ne : u ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu (K * p)).ne'
  have h_duz :
      deriv (fun uz' ↦ invariantR1 K p u uz') uz = (1 / u ^ (K * p)) * (1 / u) := by
    have hd : HasDerivAt (fun uz' ↦ invariantR1 K p u uz')
        ((1 / u ^ (K * p)) * (1 / u + 0)) uz :=
      (((hasDerivAt_id uz).div_const u).add (hasDerivAt_const uz (1 / K))).const_mul
        (1 / u ^ (K * p))
    simpa using hd.deriv
  have h_du :
      deriv (fun u' ↦ invariantR1 K p u' uz) u =
        (-(K * p) * (1 / u ^ (K * p)) * (1 / u)) * (uz / u + 1 / K) +
          (1 / u ^ (K * p)) * (-uz / u ^ 2) := by
    have hd1 := hasDerivAt_inv_rpow hu (K * p)
    have hd2 : HasDerivAt (fun u' : ℝ ↦ uz / u' + 1 / K) (-uz / u ^ 2) u := by
      have h_inv : HasDerivAt (fun u' : ℝ ↦ uz * u'⁻¹) (uz * (-(1 : ℝ) / u ^ 2)) u :=
        ((hasDerivAt_id u).inv hu.ne').const_mul uz
      have h_add : HasDerivAt (fun u' : ℝ ↦ uz * u'⁻¹ + 1 / K)
          (uz * (-(1 : ℝ) / u ^ 2) + 0) u :=
        h_inv.add (hasDerivAt_const u (1 / K))
      have h_fn : (fun u' : ℝ ↦ uz * u'⁻¹ + 1 / K) = (fun u' : ℝ ↦ uz / u' + 1 / K) := by
        ext u'; ring
      have h_val : uz * (-(1 : ℝ) / u ^ 2) + 0 = -uz / u ^ 2 := by ring
      rw [h_fn, h_val] at h_add
      exact h_add
    exact (hd1.mul hd2).deriv
  rw [prolongation1_eq_coord_sum (generalisedGenerator K p) (differentiableAt_invariantR1 hu)]
  simp only [deriv_const, mul_zero, zero_add, planarEta_generalisedGenerator,
    generalisedEta_def, prolongedEta1_generalisedGenerator, generalisedEta1_def, h_du, h_duz]
  field_simp
  ring

/-- The second-order differential invariant $w(u, u_z, u_{zz})$ is invariant under the second
prolongation $X_z^{(2)}$ of the translation generator $X_z$. -/
theorem prolongation2_translationGenerator_invariantW (K p z u uz uzz : ℝ) :
    prolongation2 translationGenerator
      (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz') z u uz uzz = 0 := by
  simp

/-- The second-order differential invariant
$w(u, u_z, u_{zz}) = \frac{1}{u^{2Kp + 1}}\left(u_{zz} + \frac{2 + Kp}{K}u_z +
\frac{1 + Kp}{K^2}u\right)$ is invariant under the second prolongation $X_G^{(2)}$ of the
generalised generator $X_G$ for $K \neq 0$ and $u > 0$. -/
@[simp]
theorem prolongation2_generalisedGenerator_invariantW {K u : ℝ} (p z uz uzz : ℝ)
    (hK : K ≠ 0) (hu : 0 < u) :
    prolongation2 (generalisedGenerator K p)
      (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz') z u uz uzz = 0 := by
  have hrpow_ne : u ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu (2 * K * p + 1)).ne'
  have h_duzz :
      deriv (fun uzz' ↦ invariantW K p u uz uzz') uzz = 1 / u ^ (2 * K * p + 1) := by
    have hd : HasDerivAt (fun uzz' ↦ invariantW K p u uz uzz')
        ((1 / u ^ (2 * K * p + 1)) * (1 + 0 + 0)) uzz :=
      (((hasDerivAt_id uzz).add (hasDerivAt_const uzz (((2 + K * p) / K) * uz))).add
        (hasDerivAt_const uzz (((1 + K * p) / K ^ 2) * u))).const_mul
        (1 / u ^ (2 * K * p + 1))
    simpa using hd.deriv
  have h_duz :
      deriv (fun uz' ↦ invariantW K p u uz' uzz) uz =
        (1 / u ^ (2 * K * p + 1)) * ((2 + K * p) / K) := by
    have hd : HasDerivAt (fun uz' ↦ invariantW K p u uz' uzz)
        ((1 / u ^ (2 * K * p + 1)) * (0 + ((2 + K * p) / K) * 1 + 0)) uz :=
      (((hasDerivAt_const uz uzz).add
        ((hasDerivAt_id uz).const_mul ((2 + K * p) / K))).add
        (hasDerivAt_const uz (((1 + K * p) / K ^ 2) * u))).const_mul
        (1 / u ^ (2 * K * p + 1))
    simpa using hd.deriv
  have h_du :
      deriv (fun u' ↦ invariantW K p u' uz uzz) u =
        (-(2 * K * p + 1) * (1 / u ^ (2 * K * p + 1)) * (1 / u)) *
          (uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u) +
        (1 / u ^ (2 * K * p + 1)) * ((1 + K * p) / K ^ 2) := by
    have hd1 := hasDerivAt_inv_rpow hu (2 * K * p + 1)
    have hd2 : HasDerivAt
        (fun u' : ℝ ↦ uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u')
        (0 + ((1 + K * p) / K ^ 2) * 1) u :=
      (hasDerivAt_const u (uzz + ((2 + K * p) / K) * uz)).add
        ((hasDerivAt_id u).const_mul ((1 + K * p) / K ^ 2))
    have h_val : (0 : ℝ) + ((1 + K * p) / K ^ 2) * 1 = (1 + K * p) / K ^ 2 := by ring
    rw [h_val] at hd2
    exact (hd1.mul hd2).deriv
  rw [prolongation2_eq_coord_sum (generalisedGenerator K p) (differentiableAt_invariantW hu)]
  simp only [deriv_const, mul_zero, zero_add, planarEta_generalisedGenerator,
    generalisedEta_def, prolongedEta1_generalisedGenerator, generalisedEta1_def,
    prolongedEta2_generalisedGenerator, generalisedEta2_def, h_du, h_duz, h_duzz]
  field_simp
  ring

end Papers.arxiv_2310_08296
