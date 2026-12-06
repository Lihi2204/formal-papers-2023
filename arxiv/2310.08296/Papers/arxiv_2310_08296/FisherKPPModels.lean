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

public import Papers.arxiv_2310_08296.AnalyticalSolutionProperties
public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

/-!
# Generalised and Classical Fisher–KPP Travelling-Wave Models

This module formalizes Section 3.2.1 and Supplementary Material Section 5.2 of Johannes G.
Borgqvist, Fredrik Ohlsson, Xingjian Zhou, and Ruth E. Baker, *Construction of integrable
generalised travelling wave models and analytical solutions using Lie symmetries*
(`arXiv:2310.08296v1`):

1. **Constant-profile reaction-diffusion sub-class (Section 3.2.1)**:
   For $F_{zG}(r_1) = a > 0$ with $Kp + 1 > 0$, the parameter-root equation
   $0 = a - (Kp + 1)\omega^2$ has roots $\omega_\pm = \pm\sqrt{a / (Kp + 1)}$. For $K > 0$,
   selecting the positive root $\omega_+ = \sqrt{a / (Kp + 1)}$ ensures $K\omega_+ > 0$ and yields
   analytical sigmoid solutions of the power-law reaction-diffusion ODE
   $$u''(z) + \frac{2 + Kp}{K}u'(z) + \frac{1 + Kp}{K^2}u(z) - a u(z)^{2Kp + 1} = 0.$$
   For the negative root $\omega_- = -\sqrt{a / (Kp + 1)}$ when $K > 0$, $K\omega_- < 0$ lies
   outside the real-root domain $(K\omega)^{-1/(Kp)}$.
2. **Exact parameter dictionary for Kaliappan's generalised Fisher–KPP model**:
   Under $K = \sqrt{(k + 1)/2}$, $p = m = (k - 1)/\sqrt{2(k + 1)}$, and $a = 1$ ($k > 1$),
   `analyticalSolution` with integration constant $-\Upsilon$ agrees identically with
   `kaliappanSolution k Upsilon`.
3. **Classical Fisher–KPP specialization and canonical traveling-front bridge**:
   Under $p = 1/\sqrt{6}$, $K = \sqrt{3/2}$, $\omega = \sqrt{2/3}$, $a = 1$, and wave speed
   $c = 5/\sqrt{6}$, `analyticalSolution` simplifies to $(1 + \Upsilon\exp(z/\sqrt{6}))^{-2}$,
   solves $u''(z) + \frac{5}{\sqrt{6}}u'(z) + u(z)(1 - u(z)) = 0$ and the full Fisher–KPP PDE, and
   for every $\Upsilon > 0$ satisfies
   `TauCeti.PDE.IsTravelingFront (fun s ↦ s * (1 - s)) fisherSpeed`.

## Main declarations

* `Papers.«arxiv-2310.08296».rdPositiveRoot`, `Papers.«arxiv-2310.08296».rdNegativeRoot`,
  `Papers.«arxiv-2310.08296».isParameterRoot_const_iff`,
  `Papers.«arxiv-2310.08296».rdPositiveRoot_solves_rd_ode`,
  `Papers.«arxiv-2310.08296».rdPositiveRoot_satisfiesAutonomousClass`,
  `Papers.«arxiv-2310.08296».not_exists_real_rpow_rdNegativeRoot`: constant-profile parameter
  roots $\omega_\pm = \pm\sqrt{a / (Kp + 1)}$, positive-root reaction-diffusion ODE verification,
  and negative-root real-power counterexample.
* `Papers.«arxiv-2310.08296».kaliappanK`,
  `Papers.«arxiv-2310.08296».analyticalSolution_kaliappan_eq_kaliappanSolution`: parameter
  dictionary reconciling `analyticalSolution` with `kaliappanSolution`.
* `Papers.«arxiv-2310.08296».fisherP`, `Papers.«arxiv-2310.08296».fisherK`,
  `Papers.«arxiv-2310.08296».fisherOmega`,
  `Papers.«arxiv-2310.08296».fisherOmega_eq_one_div_fisherK`,
  `Papers.«arxiv-2310.08296».fisherSpeed`, `Papers.«arxiv-2310.08296».analyticalSolution_fisher_eq`,
  `Papers.«arxiv-2310.08296».fisher_analyticalSolution_solves_ode`,
  `Papers.«arxiv-2310.08296».fisher_analyticalSolution_solves_pde`,
  `Papers.«arxiv-2310.08296».isTravelingFront_fisher_analyticalSolution`: classical Fisher–KPP
  parameters, closed-form wave profile, ODE/PDE verification, and canonical
  `TauCeti.PDE.IsTravelingFront` instance.

## Source correspondence

* Section 3.2.1 (displays `\label{eq:RD_model}` and `\label{eq:roots_RD}`, lines 308–323):
  `Papers.«arxiv-2310.08296».rdPositiveRoot`, `Papers.«arxiv-2310.08296».rdNegativeRoot`,
  `Papers.«arxiv-2310.08296».isParameterRoot_const_iff`,
  `Papers.«arxiv-2310.08296».rdPositiveRoot_solves_rd_ode`,
  `Papers.«arxiv-2310.08296».rdPositiveRoot_satisfiesAutonomousClass`,
  `Papers.«arxiv-2310.08296».not_exists_real_rpow_rdNegativeRoot`,
  `Papers.«arxiv-2310.08296».kaliappanK`,
  `Papers.«arxiv-2310.08296».analyticalSolution_kaliappan_eq_kaliappanSolution`.
* Supplementary Material Section 5.2 (displays `\label{eq:Fisher_KPP}` and
  `\label{eq:Fisher_param}`, lines 721–731):
  `Papers.«arxiv-2310.08296».fisherP`, `Papers.«arxiv-2310.08296».fisherK`,
  `Papers.«arxiv-2310.08296».fisherOmega`,
  `Papers.«arxiv-2310.08296».fisherOmega_eq_one_div_fisherK`,
  `Papers.«arxiv-2310.08296».fisherSpeed`,
  `Papers.«arxiv-2310.08296».analyticalSolution_fisher_eq`,
  `Papers.«arxiv-2310.08296».fisher_analyticalSolution_solves_ode`,
  `Papers.«arxiv-2310.08296».fisher_analyticalSolution_solves_pde`,
  `Papers.«arxiv-2310.08296».isTravelingFront_fisher_analyticalSolution`.

## Formalization notes

* In Section 3.2.1 (display `\label{eq:roots_RD}`, lines 316–320 of `arXiv:2310.08296v1`), both
  signs $\omega = \pm\sqrt{a / (Kp + 1)}$ are listed as producing real analytical solutions via
  $(K\omega)^{-1/(Kp)}$ when $K, p, a > 0$. However, for the negative branch
  $\omega_- = -\sqrt{a / (Kp + 1)}$, one has $K\omega_- < 0$, so $(K\omega_-)^{-1/(Kp)}$ is not a
  real root of $y^{Kp} = 1 / (K\omega_-)$ in general (witnessed at $K = 1, p = 2, a = 3$ in
  `Papers.«arxiv-2310.08296».not_exists_real_rpow_rdNegativeRoot`).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Constant-Profile Reaction-Diffusion Sub-Class (Section 3.2.1) -/

/-- The positive parameter root $\omega_+ = \sqrt{\frac{a}{Kp + 1}}$ for the constant profile
$F_{zG}(r_1) = a$. -/
noncomputable def rdPositiveRoot (K p a : ℝ) : ℝ :=
  Real.sqrt (a / (K * p + 1))

theorem rdPositiveRoot_def (K p a : ℝ) :
    rdPositiveRoot K p a = Real.sqrt (a / (K * p + 1)) := by
  rfl

@[simp, grind =]
theorem rdPositiveRoot_apply (K p a : ℝ) :
    rdPositiveRoot K p a = Real.sqrt (a / (K * p + 1)) := by
  rfl

/-- The negative parameter root $\omega_- = -\sqrt{\frac{a}{Kp + 1}}$ for the constant profile
$F_{zG}(r_1) = a$. -/
noncomputable def rdNegativeRoot (K p a : ℝ) : ℝ :=
  -Real.sqrt (a / (K * p + 1))

theorem rdNegativeRoot_def (K p a : ℝ) :
    rdNegativeRoot K p a = -Real.sqrt (a / (K * p + 1)) := by
  rfl

@[simp, grind =]
theorem rdNegativeRoot_apply (K p a : ℝ) :
    rdNegativeRoot K p a = -Real.sqrt (a / (K * p + 1)) := by
  rfl

/-- For $Kp + 1 > 0$ and $a > 0$, the positive root $\omega_+ = \sqrt{a / (Kp + 1)}$ is strictly
positive. -/
theorem rdPositiveRoot_pos {K p a : ℝ} (hKp : 0 < K * p + 1) (ha : 0 < a) :
    0 < rdPositiveRoot K p a := by
  rw [rdPositiveRoot_def]
  exact Real.sqrt_pos.mpr (div_pos ha hKp)

/-- For $Kp + 1 > 0$ and $a \ge 0$, the parameter-root equation
$0 = a - (Kp + 1)\omega^2$ for the constant profile $F_{zG}(r_1) = a$ holds if and only if
$\omega = \sqrt{a / (Kp + 1)}$ or $\omega = -\sqrt{a / (Kp + 1)}$. -/
theorem isParameterRoot_const_iff {K p a omega : ℝ} (hKp : 0 < K * p + 1) (ha : 0 ≤ a) :
    IsParameterRoot K p (fun _ ↦ a) omega ↔
      omega = rdPositiveRoot K p a ∨ omega = rdNegativeRoot K p a := by
  rw [isParameterRoot_iff, rdPositiveRoot_def, rdNegativeRoot_def]
  have hdiv_nonneg : 0 ≤ a / (K * p + 1) := div_nonneg ha (le_of_lt hKp)
  have hiff :
      0 = a - (K * p + 1) * omega ^ 2 ↔
        omega ^ 2 = Real.sqrt (a / (K * p + 1)) ^ 2 := by
    rw [Real.sq_sqrt hdiv_nonneg, eq_div_iff (ne_of_gt hKp)]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_eq_sq_iff_eq_or_eq_neg]

/-- For $K, p, a > 0$ and $1 + \Upsilon\exp(pz) > 0$, the analytical solution
$u = \mathrm{analyticalSolution}(K, p, \mathrm{rdPositiveRoot}(K, p, a), \Upsilon)$ satisfies the
power-law reaction-diffusion ODE
$$u''(z) + \frac{2 + Kp}{K}u'(z) + \frac{1 + Kp}{K^2}u(z) - a u(z)^{2Kp + 1} = 0.$$ -/
theorem rdPositiveRoot_solves_rd_ode {K p a Upsilon z : ℝ}
    (hK : 0 < K) (hp : 0 < p) (ha : 0 < a) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    deriv (deriv (analyticalSolution K p (rdPositiveRoot K p a) Upsilon)) z +
      ((2 + K * p) / K) *
        deriv (analyticalSolution K p (rdPositiveRoot K p a) Upsilon) z +
      ((1 + K * p) / K ^ 2) *
        analyticalSolution K p (rdPositiveRoot K p a) Upsilon z -
      a * (analyticalSolution K p (rdPositiveRoot K p a) Upsilon z) ^ (2 * K * p + 1) = 0 := by
  have hKp : 0 < K * p + 1 := by positivity
  have hroot : IsParameterRoot K p (fun _ ↦ a) (rdPositiveRoot K p a) :=
    (isParameterRoot_const_iff hKp (le_of_lt ha)).mpr (Or.inl rfl)
  have hKomega : 0 < K * rdPositiveRoot K p a :=
    mul_pos hK (rdPositiveRoot_pos hKp ha)
  have hsat :=
    satisfiesAutonomousClassAt_analyticalSolution hroot hKomega (ne_of_gt hp) hpos
  rw [satisfiesAutonomousClassAt_iff, autonomousClassLHS_def, autonomousClassRHS_def] at hsat
  linarith

/-- For $K, p, a > 0$, `analyticalSolution K p (rdPositiveRoot K p a) Upsilon` satisfies
`SatisfiesAutonomousClass K p (fun _ ↦ a)` on any domain $S \subseteq \mathbb{R}$ where
$1 + \Upsilon\exp(pz) > 0$. -/
theorem rdPositiveRoot_satisfiesAutonomousClass {K p a Upsilon : ℝ} {S : Set ℝ}
    (hK : 0 < K) (hp : 0 < p) (ha : 0 < a)
    (hS : ∀ z ∈ S, 0 < 1 + Upsilon * Real.exp (p * z)) :
    SatisfiesAutonomousClass K p (fun _ ↦ a)
      (analyticalSolution K p (rdPositiveRoot K p a) Upsilon) S := by
  have hKp : 0 < K * p + 1 := by positivity
  have hroot : IsParameterRoot K p (fun _ ↦ a) (rdPositiveRoot K p a) :=
    (isParameterRoot_const_iff hKp (le_of_lt ha)).mpr (Or.inl rfl)
  have hKomega : 0 < K * rdPositiveRoot K p a := mul_pos hK (rdPositiveRoot_pos hKp ha)
  exact satisfiesAutonomousClass_analyticalSolution hroot hKomega hp.ne' hS

/-- **Negative-root counterexample for the reaction-diffusion sub-class**: when $K = 1$, $p = 2$,
and $a = 3$, the negative root $\omega_- = -\sqrt{3 / (1 \cdot 2 + 1)} = -1$ satisfies
`IsParameterRoot` with $\omega_- \neq 0$, yet $K\omega_- = -1 < 0$ and no real $y$ solves
$y^{Kp} = 1 / (K\omega_-)$. -/
theorem not_exists_real_rpow_rdNegativeRoot :
    let K : ℝ := 1
    let p : ℝ := 2
    let a : ℝ := 3
    IsParameterRoot K p (fun _ ↦ a) (rdNegativeRoot K p a) ∧
      rdNegativeRoot K p a ≠ 0 ∧
      K * rdNegativeRoot K p a < 0 ∧
      (∀ y : ℝ, y ^ (2 : ℕ) ≠ 1 / (K * rdNegativeRoot K p a)) := by
  intro K p a
  have hneg1 : rdNegativeRoot K p a = -1 := by
    rw [rdNegativeRoot_def]
    dsimp only [K, p, a]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hneg1, isParameterRoot_iff]
    dsimp only [K, p, a]
    norm_num
  · rw [hneg1]
    norm_num
  · rw [hneg1]
    dsimp only [K]
    norm_num
  · intro y
    rw [hneg1]
    dsimp only [K]
    nlinarith [sq_nonneg y]

/-! ### 2. Exact Reconciliation with Kaliappan's Generalised Fisher–KPP Model -/

/-- Symmetry parameter $K(k) = \sqrt{\frac{k + 1}{2}}$ matching Kaliappan's generalised Fisher–KPP
model $u_{zz} + c u_z + u - u^k = 0$. -/
noncomputable def kaliappanK (k : ℝ) : ℝ :=
  Real.sqrt ((k + 1) / 2)

theorem kaliappanK_def (k : ℝ) :
    kaliappanK k = Real.sqrt ((k + 1) / 2) := by
  rfl

@[simp, grind =]
theorem kaliappanK_apply (k : ℝ) :
    kaliappanK k = Real.sqrt ((k + 1) / 2) := by
  rfl

/-- For $k > 1$, the symmetry parameter $K(k) = \sqrt{(k + 1)/2}$ is strictly positive. -/
theorem kaliappanK_pos {k : ℝ} (hk : 1 < k) : 0 < kaliappanK k := by
  rw [kaliappanK_def]
  exact Real.sqrt_pos.mpr (by linarith)

/-- For $k > 1$, $K(k)^2 = (k + 1)/2$. -/
theorem kaliappanK_sq {k : ℝ} (hk : 1 < k) : kaliappanK k ^ 2 = (k + 1) / 2 := by
  rw [kaliappanK_def]
  exact Real.sq_sqrt (by linarith)

private lemma sqrt_two_mul_add_one_eq_two_mul_kaliappanK (k : ℝ) :
    Real.sqrt (2 * (k + 1)) = 2 * kaliappanK k := by
  have h1 : (2 : ℝ) * (k + 1) = 2 ^ 2 * ((k + 1) / 2) := by ring
  rw [kaliappanK_def, h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- For $k > 1$, the product $K(k) m(k)$ of the symmetry scale $K(k) = \sqrt{(k + 1)/2}$ and
Kaliappan's rate $m(k) = (k - 1)/\sqrt{2(k + 1)}$ equals $(k - 1)/2$. -/
theorem kaliappanK_mul_kaliappanRate {k : ℝ} (hk : 1 < k) :
    kaliappanK k * kaliappanRate k = (k - 1) / 2 := by
  rw [kaliappanRate_def, sqrt_two_mul_add_one_eq_two_mul_kaliappanK k]
  have hK : kaliappanK k ≠ 0 := ne_of_gt (kaliappanK_pos hk)
  field_simp

/-- For $k > 1$, the nonlinearity exponent $2 K(k) m(k) + 1$ equals $k$. -/
theorem kaliappan_nonlinear_exponent {k : ℝ} (hk : 1 < k) :
    2 * (kaliappanK k * kaliappanRate k) + 1 = k := by
  rw [kaliappanK_mul_kaliappanRate hk]
  ring

/-- For $k > 1$, the first-derivative coefficient $\frac{2 + K(k) m(k)}{K(k)}$ equals Kaliappan's
wave speed $c(k) = \frac{k + 3}{\sqrt{2(k + 1)}}$. -/
theorem kaliappan_uz_coeff_eq_kaliappanSpeed {k : ℝ} (hk : 1 < k) :
    (2 + kaliappanK k * kaliappanRate k) / kaliappanK k = kaliappanSpeed k := by
  rw [kaliappanK_mul_kaliappanRate hk, kaliappanSpeed_def,
    sqrt_two_mul_add_one_eq_two_mul_kaliappanK k]
  have hK : kaliappanK k ≠ 0 := ne_of_gt (kaliappanK_pos hk)
  field_simp
  ring

/-- For $k > 1$, the linear coefficient $\frac{1 + K(k) m(k)}{K(k)^2}$ equals $1$. -/
theorem kaliappan_u_coeff_eq_one {k : ℝ} (hk : 1 < k) :
    (1 + kaliappanK k * kaliappanRate k) / kaliappanK k ^ 2 = 1 := by
  rw [kaliappanK_mul_kaliappanRate hk, kaliappanK_sq hk]
  have hk1 : k + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For $k > 1$, the positive parameter root $\omega_+ = \sqrt{1 / (K(k) m(k) + 1)}$ equals
$1 / K(k)$, so $K(k)\omega_+ = 1$ and the carrying capacity equals $1$. -/
theorem kaliappanK_mul_rdPositiveRoot {k : ℝ} (hk : 1 < k) :
    kaliappanK k * rdPositiveRoot (kaliappanK k) (kaliappanRate k) 1 = 1 := by
  rw [rdPositiveRoot_def, kaliappanK_mul_kaliappanRate hk, kaliappanK_def,
    ← Real.sqrt_mul (by linarith)]
  have h1 : (k + 1) / 2 * (1 / ((k - 1) / 2 + 1)) = 1 := by
    have hk1 : k + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h1, Real.sqrt_one]

/-- **Exact reconciliation with Kaliappan's analytical solution**: under the parameter dictionary
$K = \sqrt{(k + 1)/2}$, $p = m = (k - 1)/\sqrt{2(k + 1)}$, and $a = 1$, `analyticalSolution` with
integration constant $-\Upsilon$ is identically equal to `kaliappanSolution k Upsilon`. -/
theorem analyticalSolution_kaliappan_eq_kaliappanSolution {k : ℝ} (Upsilon z : ℝ)
    (hk : 1 < k) (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    analyticalSolution (kaliappanK k) (kaliappanRate k)
      (rdPositiveRoot (kaliappanK k) (kaliappanRate k) 1) (-Upsilon) z =
      kaliappanSolution k Upsilon z := by
  rw [analyticalSolution_def, kaliappanSolution_def, kaliappanK_mul_rdPositiveRoot hk,
    kaliappanK_mul_kaliappanRate hk, Real.one_rpow, div_one, one_mul]
  have hexp : 1 / ((k - 1) / 2) = 2 / (k - 1) := one_div_div (k - 1) 2
  have hsub :
      1 + -Upsilon * Real.exp (kaliappanRate k * z) =
        1 - Upsilon * Real.exp (kaliappanRate k * z) := by
    ring
  rw [hexp, hsub, one_div, one_div, Real.inv_rpow (le_of_lt hpos)]

/-! ### 3. Classical Fisher–KPP Specialization and Traveling-Front Bridge -/

/-- The classical Fisher–KPP exponential rate $p = \frac{1}{\sqrt{6}}$. -/
noncomputable def fisherP : ℝ :=
  1 / Real.sqrt 6

theorem fisherP_def : fisherP = 1 / Real.sqrt 6 := by
  rfl

@[simp, grind =]
theorem fisherP_apply : fisherP = 1 / Real.sqrt 6 := by
  rfl

/-- The classical Fisher–KPP symmetry parameter $K = \sqrt{\frac{3}{2}}$. -/
noncomputable def fisherK : ℝ :=
  Real.sqrt (3 / 2)

theorem fisherK_def : fisherK = Real.sqrt (3 / 2) := by
  rfl

@[simp, grind =]
theorem fisherK_apply : fisherK = Real.sqrt (3 / 2) := by
  rfl

/-- The classical Fisher–KPP positive parameter root $\omega = \sqrt{\frac{2}{3}}$. -/
noncomputable def fisherOmega : ℝ :=
  Real.sqrt (2 / 3)

theorem fisherOmega_def : fisherOmega = Real.sqrt (2 / 3) := by
  rfl

@[simp, grind =]
theorem fisherOmega_apply : fisherOmega = Real.sqrt (2 / 3) := by
  rfl

/-- The classical Fisher–KPP travelling-wave speed $c = \frac{5}{\sqrt{6}}$. -/
noncomputable def fisherSpeed : ℝ :=
  5 / Real.sqrt 6

theorem fisherSpeed_def : fisherSpeed = 5 / Real.sqrt 6 := by
  rfl

@[simp, grind =]
theorem fisherSpeed_apply : fisherSpeed = 5 / Real.sqrt 6 := by
  rfl

private lemma sqrt_six_eq_two_mul_fisherK : Real.sqrt 6 = 2 * fisherK := by
  have h6 : (6 : ℝ) = 2 ^ 2 * (3 / 2) := by norm_num
  rw [fisherK_def, h6, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The classical Fisher–KPP parameters satisfy $K p = 1 / 2$. -/
theorem fisherK_mul_fisherP : fisherK * fisherP = 1 / 2 := by
  rw [fisherP_def, sqrt_six_eq_two_mul_fisherK]
  have hK : fisherK ≠ 0 := by
    rw [fisherK_def]
    positivity
  field_simp

/-- The classical Fisher–KPP parameters satisfy $K \omega = 1$. -/
theorem fisherK_mul_fisherOmega : fisherK * fisherOmega = 1 := by
  rw [fisherK_def, fisherOmega_def, ← Real.sqrt_mul (by norm_num)]
  norm_num

/-- The classical Fisher–KPP parameter root satisfies $\omega = 1 / K$. -/
theorem fisherOmega_eq_one_div_fisherK : fisherOmega = 1 / fisherK := by
  have hK : fisherK ≠ 0 := by
    rw [fisherK_def]
    positivity
  have h1 := fisherK_mul_fisherOmega
  field_simp
  linarith

/-- For the classical Fisher–KPP parameters with $a = 1$, the positive root `rdPositiveRoot` equals
$\omega = \sqrt{2/3}$. -/
theorem rdPositiveRoot_fisher : rdPositiveRoot fisherK fisherP 1 = fisherOmega := by
  rw [rdPositiveRoot_def, fisherK_mul_fisherP, fisherOmega_def]
  norm_num

/-- The carrying capacity $(K\omega)^{-1/(Kp)}$ of the classical Fisher–KPP model equals $1$. -/
theorem carryingCapacity_fisher : carryingCapacity fisherK fisherP fisherOmega = 1 := by
  rw [carryingCapacity_def, fisherK_mul_fisherOmega, Real.one_rpow, div_one]

/-- The first-derivative coefficient $\frac{2 + Kp}{K}$ of the classical Fisher–KPP model equals
the wave speed $c = \frac{5}{\sqrt{6}}$. -/
theorem fisher_coeff_uz : (2 + fisherK * fisherP) / fisherK = fisherSpeed := by
  rw [fisherK_mul_fisherP, fisherSpeed_def, sqrt_six_eq_two_mul_fisherK]
  have hK : fisherK ≠ 0 := by
    rw [fisherK_def]
    positivity
  field_simp
  norm_num

/-- The linear coefficient $\frac{1 + Kp}{K^2}$ of the classical Fisher–KPP model equals $1$. -/
theorem fisher_coeff_u : (1 + fisherK * fisherP) / fisherK ^ 2 = 1 := by
  rw [fisherK_mul_fisherP, fisherK_def, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The nonlinear exponent $2Kp + 1$ of the classical Fisher–KPP model equals $2$. -/
theorem fisher_exponent : 2 * (fisherK * fisherP) + 1 = 2 := by
  rw [fisherK_mul_fisherP]
  norm_num

/-- Explicit closed form $u(z) = (1 + \Upsilon\exp(z/\sqrt{6}))^{-2}$ of the classical Fisher–KPP
analytical travelling-wave solution. -/
theorem analyticalSolution_fisher_eq (Upsilon z : ℝ) :
    analyticalSolution fisherK fisherP fisherOmega Upsilon z =
      1 / (1 + Upsilon * Real.exp (fisherP * z)) ^ (2 : ℝ) := by
  rw [analyticalSolution_def, fisherK_mul_fisherOmega, fisherK_mul_fisherP]
  norm_num

/-- **Classical Fisher–KPP analytical travelling-wave ODE theorem**: for
$1 + \Upsilon\exp(z/\sqrt{6}) > 0$, the sigmoid solution
$u = \mathrm{analyticalSolution}(\sqrt{3/2}, 1/\sqrt{6}, \sqrt{2/3}, \Upsilon)$ satisfies
$$u''(z) + \frac{5}{\sqrt{6}} u'(z) + u(z)(1 - u(z)) = 0.$$ -/
theorem fisher_analyticalSolution_solves_ode (Upsilon z : ℝ)
    (hpos : 0 < 1 + Upsilon * Real.exp (fisherP * z)) :
    deriv (deriv (analyticalSolution fisherK fisherP fisherOmega Upsilon)) z +
      fisherSpeed * deriv (analyticalSolution fisherK fisherP fisherOmega Upsilon) z +
      analyticalSolution fisherK fisherP fisherOmega Upsilon z *
        (1 - analyticalSolution fisherK fisherP fisherOmega Upsilon z) = 0 := by
  have hK : 0 < fisherK := by
    rw [fisherK_def]
    positivity
  have hp : 0 < fisherP := by
    rw [fisherP_def]
    positivity
  have hode := rdPositiveRoot_solves_rd_ode hK hp zero_lt_one hpos
  rw [rdPositiveRoot_fisher, fisher_coeff_uz, fisher_coeff_u] at hode
  have hexp : 2 * fisherK * fisherP + 1 = (2 : ℝ) := by
    rw [mul_assoc, fisher_exponent]
  rw [hexp, Real.rpow_two] at hode
  linarith

/-- **Classical Fisher–KPP analytical travelling-wave PDE theorem**: whenever
$1 + \Upsilon\exp((x - c t)/\sqrt{6}) > 0$ (in particular globally for $\Upsilon \ge 0$), the
travelling-wave field $u(x, t) = (1 + \Upsilon\exp((x - c t)/\sqrt{6}))^{-2}$ with
$c = 5/\sqrt{6}$ solves the logistic Fisher–KPP reaction-diffusion PDE
$\partial_t u = \partial_{xx} u + u(1 - u)$ at $(x, t)$. -/
theorem fisher_analyticalSolution_solves_pde (Upsilon x t : ℝ)
    (hpos : 0 < 1 + Upsilon * Real.exp (fisherP * (x - fisherSpeed * t))) :
    reactionDiffusionAdvectionPDE (fun _ ↦ 1) (fun _ ↦ 0) (fun s ↦ s * (1 - s))
      (fun x' t' ↦
        analyticalSolution fisherK fisherP fisherOmega Upsilon (x' - fisherSpeed * t'))
      x t := by
  have hK : fisherK ≠ 0 := by
    rw [fisherK_def]
    positivity
  have hp : fisherP ≠ 0 := by
    rw [fisherP_def]
    positivity
  have hu_diff : DifferentiableAt ℝ (analyticalSolution fisherK fisherP fisherOmega Upsilon)
      (x - fisherSpeed * t) :=
    (hasDerivAt_analyticalSolution hK hp hpos).differentiableAt
  rw [reactionDiffusionAdvectionPDE_travellingWave_iff _ _ _ fisherSpeed _ x t hu_diff,
    travellingWaveODE_iff]
  simp only [one_mul, zero_add]
  linarith [fisher_analyticalSolution_solves_ode Upsilon (x - fisherSpeed * t) hpos]

/-- **Canonical Fisher–KPP traveling-front bridge**: for every $\Upsilon > 0$, the Lie-symmetry
analytical solution $u(z) = (1 + \Upsilon\exp(z/\sqrt{6}))^{-2}$ is a canonical `C²` traveling
front (`TauCeti.PDE.IsTravelingFront`) of the logistic Fisher–KPP equation
$u_t = u_{xx} + u(1 - u)$ at wave speed $c = 5/\sqrt{6}$. -/
theorem isTravelingFront_fisher_analyticalSolution {Upsilon : ℝ} (hUps : 0 < Upsilon) :
    TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) fisherSpeed
      (analyticalSolution fisherK fisherP fisherOmega Upsilon) := by
  have hK : 0 < fisherK := by
    rw [fisherK_def]
    positivity
  have hp : 0 < fisherP := by
    rw [fisherP_def]
    positivity
  have homega : 0 < fisherOmega := by
    rw [fisherOmega_def]
    positivity
  have hKomega : 0 < fisherK * fisherOmega := mul_pos hK homega
  have hfn : analyticalSolution fisherK fisherP fisherOmega Upsilon =
      fun z : ℝ ↦ ((1 + Upsilon * Real.exp (fisherP * z)) ^ 2)⁻¹ := by
    ext z
    rw [analyticalSolution_fisher_eq, Real.rpow_two, one_div]
  have hcd : ContDiff ℝ 2 (analyticalSolution fisherK fisherP fisherOmega Upsilon) := by
    rw [hfn]
    have hden_cd : ContDiff ℝ 2 (fun z : ℝ ↦ (1 + Upsilon * Real.exp (fisherP * z)) ^ 2) :=
      (contDiff_const.add
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))).pow 2
    exact hden_cd.inv fun z ↦ by positivity
  rw [TauCeti.PDE.isTravelingFront_iff]
  refine ⟨hcd, fun z ↦ ?_, strictAnti_analyticalSolution hK hp homega hUps, ?_,
    tendsto_analyticalSolution_atTop fisherOmega hK hp hUps, fun z ↦ ?_⟩
  · have hpos : 0 < 1 + Upsilon * Real.exp (fisherP * z) := by positivity
    refine ⟨analyticalSolution_pos hKomega hpos, ?_⟩
    have hlt := analyticalSolution_lt_carryingCapacity hK hp homega hUps z
    rwa [carryingCapacity_fisher] at hlt
  · have hbot := tendsto_analyticalSolution_atBot (K := fisherK) fisherOmega Upsilon hp
    rwa [carryingCapacity_fisher] at hbot
  · have hpos : 0 < 1 + Upsilon * Real.exp (fisherP * z) := by positivity
    have hlt1 : analyticalSolution fisherK fisherP fisherOmega Upsilon z < 1 := by
      have hlt := analyticalSolution_lt_carryingCapacity hK hp homega hUps z
      rwa [carryingCapacity_fisher] at hlt
    have hmem : analyticalSolution fisherK fisherP fisherOmega Upsilon z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(analyticalSolution_pos hKomega hpos).le, hlt1.le⟩
    rw [TauCeti.PDE.kppExt_of_mem_Icc hmem]
    exact fisher_analyticalSolution_solves_ode Upsilon z hpos

end Papers.arxiv_2310_08296
