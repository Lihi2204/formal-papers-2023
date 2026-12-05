module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lack of Exponential Stability via Spectral Mode Analysis

Section 5 lack-of-exponential-stability analysis for the one-dimensional porous thermoelastic
system with Gurtin–Pipkin thermal law of Ahmima and Fareh (`arXiv:2307.04697`), formalized under
standard Lean axioms.

Whenever $\gamma_g = 0$, or $\gamma_g \neq 0$ and $\chi_g \neq 0$ (equivalently $\gamma_g = 0 \lor
\chi_g \neq 0$), the contraction semigroup $S(t) = e^{-t \mathcal{A}}$ on $\mathcal{H}$ fails to be
uniformly exponentially stable (`Theorem \ref{TH4}`). Using the Prüss / Gearhart–Prüss
imaginary-axis criterion, we construct trigonometric-history modes $U_n = U_{n,\mathrm{re}} +
i U_{n,\mathrm{im}}$ at resonant frequencies $\lambda_n = \sqrt{\mu / \rho}\,n$ solving
$(i \lambda_n I + \mathcal{A}) U_n = F_n$ with $\|F_n\|_{\mathcal{H}}^2 = \pi / (2 \rho)$ while
$\|U_{n,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{n,\mathrm{im}}\|_{\mathcal{H}}^2 \to \infty$.

## Main declarations & source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 5 Prüss criterion (`lines 1645–1654`):
  `contractionSemigroup_exponentially_stable_iff_lower_bound_imag`,
  `contractionSemigroup_exponentially_stable_iff_lower_bound_imag_real`,
  `solutionSemigroup_exponentially_stable_iff_lower_bound_imag`.
* Resonant symbol system and mode family (`\eqref{41}`–`\eqref{48}`, `lines 1657–1810`):
  `instabilityFreq`, `symbolP1`, `symbolP2`, `symbolP3`, `symbolK1`, `symbolK2`, `coeffA`,
  `coeffB`, `coeffC`, `symbol_system_eq`, `forcingMode`, `norm_forcingMode_sq`, `modeRe`, `modeIm`,
  `mode_imag_axis_re`, `mode_imag_axis_im`, `norm_mode_sq_ge_freq_mul_coeffA`,
  `norm_mode_sq_ge_schur_mul_coeffA`.
* Four asymptotic cases (`lines 1811–1868`): `tendsto_coeffA_case1`, `tendsto_norm_mode_sq_case1`,
  `coeffA_eq_of_gammaG_eq_zero`, `tendsto_coeffA_bounded_part_case2`, `tendsto_norm_coeffA_case2`,
  `tendsto_norm_mode_sq_case2`, `tendsto_norm_coeffA_case3`, `tendsto_norm_mode_sq_case3`,
  `tendsto_coeffA_case4`, `tendsto_norm_mode_sq_case4`.
* Theorem `\ref{TH4}` (`lines 1639–1643`) and non-vacuity witnesses:
  `not_solutionSemigroup_isUniformlyExponentiallyStable`,
  `not_solutionSemigroup_isUniformlyExponentiallyStable_of_or`,
  `not_exists_uniform_energy_exponential_decay`, `not_exists_uniform_paperEnergy_exponential_decay`,
  `not_gammaZeroMedium_isUniformlyExponentiallyStable`,
  `not_chiNeZeroMedium_isUniformlyExponentiallyStable`.

## Formalization Notes

* In `\eqref{41}`₂ and `\eqref{42}`₁ (`line 1657`), the forcing prints $\sin(n \pi) = 0$ instead of
  $\sin(n x)$ required by $\|F_n\|_{\mathcal{H}} = \sqrt{\pi / (2 \rho)}$ and `\eqref{42'}`;
  `forcingMode` uses `(1 / P.ρ) • DirichletH1.valueL (sinMode n)`.
* In Section 5 (`lines 1806–1825`, Bullet 2), writing $\chi_g \gamma_g$ for
  $(\rho / \mu - J / \alpha) \gamma_g + \rho \beta^2 / \alpha$ and setting $\gamma_g = 0$ drops
  $\rho \beta^2 / \alpha \neq 0$: when $\gamma_g = 0$, the bounded part of $A_n$ tends to
  $-\alpha \mu (\rho / \mu - J / \alpha) / (b^2 \rho)$ (`tendsto_coeffA_bounded_part_case2`), while
  $-\beta^2 \mu / (b^2 \rho \widehat{\kappa}(\lambda_n))$ drives $\|A_n\| \to \infty$
  (`tendsto_norm_coeffA_case2`) and $\|U_n\|_{\mathcal{H}}^2 \to \infty$
  (`tendsto_norm_mode_sq_case2`), preserving Theorem `\ref{TH4}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Prüss / Gearhart–Prüss Imaginary-Axis Lower-Bound Criterion -/

/-- **Unnumbered Theorem (Section 5, `lines 1645–1654`, complex Hilbert space):** a complex-linear
contraction semigroup $S(t) = e^{t \mathcal{B}}$ on a complex Hilbert space $H$ is uniformly
exponentially stable if and only if there exists $m > 0$ such that
$m \|U\| \le \|(i \lambda I - \mathcal{B}) U\|$ for all $\lambda \in \mathbb{R}$ and
$U \in D(\mathcal{B})$. -/
theorem contractionSemigroup_exponentially_stable_iff_lower_bound_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧
        ∀ (lam : ℝ) (U : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
          m * ‖(U : H)‖ ≤
            ‖((lam : ℂ) * Complex.I) • (U : H) -
              S.toStronglyContinuousSemigroup.complexGenerator hS U‖ :=
  S.isUniformlyExponentiallyStable_iff_exists_lower_bound_imag hS

/-- **Unnumbered Theorem (Section 5, `lines 1645–1654`, real Hilbert space):** a contraction
semigroup $S(t) = e^{t \mathcal{B}}$ on a real Hilbert space $H$ is uniformly exponentially stable
if and only if there exists $m > 0$ such that
$m^2 (\|x\|^2 + \|y\|^2) \le \|-\lambda y - \mathcal{B} x\|^2 + \|\lambda x - \mathcal{B} y\|^2$
for all $\lambda \in \mathbb{R}$ and $x, y \in D(\mathcal{B})$. -/
theorem contractionSemigroup_exponentially_stable_iff_lower_bound_imag_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ContractionSemigroup H) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧
        ∀ (lam : ℝ) (x y : S.toStronglyContinuousSemigroup.generator.domain),
          m ^ 2 * (‖(x : H)‖ ^ 2 + ‖(y : H)‖ ^ 2) ≤
            ‖-(lam • (y : H)) - S.toStronglyContinuousSemigroup.generator x‖ ^ 2 +
              ‖lam • (x : H) - S.toStronglyContinuousSemigroup.generator y‖ ^ 2 :=
  S.isUniformlyExponentiallyStable_iff_exists_lower_bound_imag_real

/-- Cast an element of `(systemOperator P K).domain` to the generator domain of
`solutionSemigroup P K`. -/
def toGeneratorDomain (P : PorousMedium) (K : MemoryKernel) (U : (systemOperator P K).domain) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.generator.domain :=
  ⟨(U : EnergySpace P K), by rw [solutionSemigroup_generator, LinearPMap.neg_domain]; exact U.2⟩

/-- Definitional formula for `toGeneratorDomain`. -/
theorem toGeneratorDomain_def (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (toGeneratorDomain P K U : EnergySpace P K) = (U : EnergySpace P K) := by rfl

@[simp]
theorem coe_toGeneratorDomain (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (toGeneratorDomain P K U : EnergySpace P K) = (U : EnergySpace P K) := by rfl

/-- Evaluation of `(solutionSemigroup P K).generator` on `toGeneratorDomain P K U` equals
`-systemOperator P K U`. -/
@[simp]
theorem generator_toGeneratorDomain (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.generator (toGeneratorDomain P K U) =
      -systemOperator P K U := by
  have h1 : ∀ (B : EnergySpace P K →ₗ.[ℝ] EnergySpace P K)
      (hB : (solutionSemigroup P K).toStronglyContinuousSemigroup.generator = B)
      (hx : (U : EnergySpace P K) ∈ B.domain),
      (solutionSemigroup P K).toStronglyContinuousSemigroup.generator ⟨(U : EnergySpace P K),
        hB ▸ hx⟩ = B ⟨(U : EnergySpace P K), hx⟩ := by rintro _ rfl _; rfl
  exact (h1 (-systemOperator P K) (solutionSemigroup_generator P K) U.2).trans
    (LinearPMap.neg_apply (systemOperator P K) U)

/-- Specialization of the real Prüss theorem to `solutionSemigroup P K` with generator
$\mathcal{B} = -\mathcal{A}$ on `EnergySpace P K`. -/
theorem solutionSemigroup_exponentially_stable_iff_lower_bound_imag
    (P : PorousMedium) (K : MemoryKernel) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧
        ∀ (lam : ℝ) (x y : (systemOperator P K).domain),
          m ^ 2 * (‖(x : EnergySpace P K)‖ ^ 2 + ‖(y : EnergySpace P K)‖ ^ 2) ≤
            ‖-(lam • (y : EnergySpace P K)) + systemOperator P K x‖ ^ 2 +
              ‖lam • (x : EnergySpace P K) + systemOperator P K y‖ ^ 2 := by
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  rw [contractionSemigroup_exponentially_stable_iff_lower_bound_imag_real]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨fun h lam x y ↦ ?_, fun h lam x y ↦ ?_⟩
  · simpa only [coe_toGeneratorDomain, generator_toGeneratorDomain, sub_neg_eq_add] using
      h lam (toGeneratorDomain P K x) (toGeneratorDomain P K y)
  · let vx : EnergySpace P K := x.1; let vy : EnergySpace P K := y.1
    have hx : vx ∈ (systemOperator P K).domain := by
      have hm : vx ∈ S.generator.domain := x.2
      rwa [solutionSemigroup_generator, LinearPMap.neg_domain] at hm
    have hy : vy ∈ (systemOperator P K).domain := by
      have hm : vy ∈ S.generator.domain := y.2
      rwa [solutionSemigroup_generator, LinearPMap.neg_domain] at hm
    have hex : toGeneratorDomain P K ⟨vx, hx⟩ = x := Subtype.ext rfl
    have hey : toGeneratorDomain P K ⟨vy, hy⟩ = y := Subtype.ext rfl
    rw [← hex, ← hey, coe_toGeneratorDomain, coe_toGeneratorDomain,
      generator_toGeneratorDomain, generator_toGeneratorDomain, sub_neg_eq_add, sub_neg_eq_add]
    exact h lam ⟨vx, hx⟩ ⟨vy, hy⟩

/-! ### Section 2: Resonant Frequencies, $3 \times 3$ Symbol System, and Mode Amplitudes -/

/-- Resonant elastic eigenfrequency $\lambda_n = \sqrt{\mu / \rho}\,n$ (`line 1774`). -/
def instabilityFreq (P : PorousMedium) (n : ℕ) : ℝ := Real.sqrt (P.μ / P.ρ) * (n : ℝ)

/-- Definitional formula for `instabilityFreq`. -/
theorem instabilityFreq_def (P : PorousMedium) (n : ℕ) :
    instabilityFreq P n = Real.sqrt (P.μ / P.ρ) * (n : ℝ) := by rfl

/-- Strict positivity $\lambda_n > 0$ for $n \ge 1$. -/
theorem instabilityFreq_pos (P : PorousMedium) {n : ℕ} (hn : 1 ≤ n) : 0 < instabilityFreq P n := by
  rw [instabilityFreq_def]
  exact mul_pos (Real.sqrt_pos.2 (div_pos P.hμ P.hρ))
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn))

/-- Nonvanishing $\lambda_n \neq 0$ for $n \ge 1$. -/
theorem instabilityFreq_ne_zero (P : PorousMedium) {n : ℕ} (hn : 1 ≤ n) :
    instabilityFreq P n ≠ 0 := (instabilityFreq_pos P hn).ne'

/-- Squared resonant frequency identity $\lambda_n^2 = (\mu / \rho) n^2$. -/
theorem instabilityFreq_sq (P : PorousMedium) (n : ℕ) :
    instabilityFreq P n ^ 2 = (P.μ / P.ρ) * (n : ℝ) ^ 2 := by
  rw [instabilityFreq_def, mul_pow, Real.sq_sqrt (div_pos P.hμ P.hρ).le]

/-- Exact dispersion relation $\rho \lambda_n^2 = \mu n^2$. -/
theorem rho_mul_instabilityFreq_sq (P : PorousMedium) (n : ℕ) :
    P.ρ * instabilityFreq P n ^ 2 = P.μ * (n : ℝ) ^ 2 := by
  rw [instabilityFreq_sq]; field_simp [P.hρ.ne']

/-- Divergence $\lambda_n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_instabilityFreq_atTop (P : PorousMedium) :
    Tendsto (instabilityFreq P) atTop atTop :=
  (Tendsto.const_mul_atTop (Real.sqrt_pos.2 (div_pos P.hμ P.hρ)) tendsto_natCast_atTop_atTop).congr
    fun n ↦ (instabilityFreq_def P n).symm

/-- First diagonal symbol $p_1(\lambda_n) = \rho \lambda_n^2 - \mu n^2$ (`line 1758`). -/
def symbolP1 (P : PorousMedium) (n : ℕ) : ℂ :=
  (P.ρ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 - (P.μ : ℂ) * (n : ℂ) ^ 2

/-- Definitional formula for `symbolP1`. -/
theorem symbolP1_def (P : PorousMedium) (n : ℕ) :
    symbolP1 P n = (P.ρ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 - (P.μ : ℂ) * (n : ℂ) ^ 2 := by rfl

/-- Second diagonal symbol $p_2(\lambda_n) = J \lambda_n^2 - \xi - \alpha n^2$ (`line 1759`). -/
def symbolP2 (P : PorousMedium) (n : ℕ) : ℂ :=
  (P.J : ℂ) * (instabilityFreq P n : ℂ) ^ 2 - (P.ξ : ℂ) - (P.α : ℂ) * (n : ℂ) ^ 2

/-- Definitional formula for `symbolP2`. -/
theorem symbolP2_def (P : PorousMedium) (n : ℕ) :
    symbolP2 P n =
      (P.J : ℂ) * (instabilityFreq P n : ℂ) ^ 2 - (P.ξ : ℂ) - (P.α : ℂ) * (n : ℂ) ^ 2 := by rfl

/-- Third diagonal symbol $p_3(\lambda_n) = -c \lambda_n^2 + n^2 (g(0) - \widehat{\kappa})$
(`line 1760`). -/
def symbolP3 (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ :=
  -(P.c : ℂ) * (instabilityFreq P n : ℂ) ^ 2 +
    (n : ℂ) ^ 2 * ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n))

/-- Definitional formula for `symbolP3`. -/
theorem symbolP3_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    symbolP3 P K n = -(P.c : ℂ) * (instabilityFreq P n : ℂ) ^ 2 +
      (n : ℂ) ^ 2 * ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n)) := by rfl

/-- Numerator symbol $K_1 = p_2(\lambda_n) p_3(\lambda_n) + (\beta n \lambda_n)^2$ (`line 1770`). -/
def symbolK1 (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ :=
  symbolP2 P n * symbolP3 P K n + ((P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ)) ^ 2

/-- Definitional formula for `symbolK1`. -/
theorem symbolK1_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    symbolK1 P K n =
      symbolP2 P n * symbolP3 P K n + ((P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ)) ^ 2 := by
  rfl

/-- Denominator symbol $K_2 = (b n)^2 p_3(\lambda_n) \in \mathbb{C}$ (`line 1771`). -/
def symbolK2 (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ :=
  ((P.b : ℂ) * (n : ℂ)) ^ 2 * symbolP3 P K n

/-- Definitional formula for `symbolK2`. -/
theorem symbolK2_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    symbolK2 P K n = ((P.b : ℂ) * (n : ℂ)) ^ 2 * symbolP3 P K n := by rfl

/-- Vanishing of $p_1(\lambda_n)$ at $\lambda_n = \sqrt{\mu / \rho}\,n$ (`line 1774`). -/
@[simp]
theorem symbolP1_eq_zero (P : PorousMedium) (n : ℕ) : symbolP1 P n = 0 := by
  rw [symbolP1_def]
  have h := congrArg Complex.ofReal (rho_mul_instabilityFreq_sq P n)
  push_cast at h; linear_combination h

/-- Factorization $p_3(\lambda_n) = -(\lambda_n^2 / \mu) (\gamma_g + \rho \widehat{\kappa})$. -/
theorem symbolP3_eq (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    symbolP3 P K n = -((instabilityFreq P n : ℂ) ^ 2 / (P.μ : ℂ)) *
      ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)) := by
  rw [symbolP3_def, gammaG_def]
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  have hdisp : (P.μ : ℂ) * (n : ℂ) ^ 2 = (P.ρ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 := by
    simpa using congrArg Complex.ofReal (rho_mul_instabilityFreq_sq P n).symm
  apply mul_left_cancel₀ hμ
  push_cast; field_simp [hμ]; linear_combination
    ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n)) * hdisp

/-- Nonvanishing of `symbolP3 P K n` for $n \ge 1$. -/
theorem symbolP3_ne_zero (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    symbolP3 P K n ≠ 0 := by
  rw [symbolP3_eq]
  have hlam : (instabilityFreq P n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (instabilityFreq_ne_zero P hn)
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hlam) hμ))
    (gammaG_add_mul_fourierKappa_ne_zero P K (instabilityFreq_pos P hn))

/-- Explicit `\eqref{48}` expansion of `symbolK2 P K n`. -/
theorem symbolK2_eq (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    symbolK2 P K n = -((P.b ^ 2 * P.ρ : ℂ) / (P.μ : ℂ) ^ 2) *
      ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)) *
      (instabilityFreq P n : ℂ) ^ 4 := by
  rw [symbolK2_def, symbolP3_eq]
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  have hdisp : (P.μ : ℂ) * (n : ℂ) ^ 2 = (P.ρ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 := by
    simpa using congrArg Complex.ofReal (rho_mul_instabilityFreq_sq P n).symm
  apply mul_left_cancel₀ (pow_ne_zero 2 hμ); field_simp [hμ]
  linear_combination -(P.b : ℂ) ^ 2 * (instabilityFreq P n : ℂ) ^ 2 *
    ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)) * hdisp

/-- Nonvanishing of `symbolK2 P K n` for $n \ge 1$. -/
theorem symbolK2_ne_zero (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    symbolK2 P K n ≠ 0 := by
  rw [symbolK2_def]
  have hb : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hb.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hb hn_ne)) (symbolP3_ne_zero P K hn)

/-- Explicit expansion of `symbolK1 P K n` (`line 1783` / `\eqref{47}`). -/
theorem symbolK1_eq (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    symbolK1 P K n =
      ((P.α : ℂ) / (P.μ : ℂ)) *
        (((P.ρ / P.μ - P.J / P.α : ℝ) : ℂ) +
          (P.ξ : ℂ) / ((P.α : ℂ) * (instabilityFreq P n : ℂ) ^ 2)) *
        ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)) *
        (instabilityFreq P n : ℂ) ^ 4 +
      ((P.ρ * P.β ^ 2 : ℝ) : ℂ) / (P.μ : ℂ) * (instabilityFreq P n : ℂ) ^ 4 := by
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  have hα : (P.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hα.ne'
  have hlam : (instabilityFreq P n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (instabilityFreq_ne_zero P hn)
  have hn2 : (n : ℂ) ^ 2 = (P.ρ : ℂ) / (P.μ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 := by
    have hdisp : (P.μ : ℂ) * (n : ℂ) ^ 2 = (P.ρ : ℂ) * (instabilityFreq P n : ℂ) ^ 2 := by
      simpa using congrArg Complex.ofReal (rho_mul_instabilityFreq_sq P n).symm
    apply mul_left_cancel₀ hμ; field_simp [hμ]; linear_combination hdisp
  rw [symbolK1_def, symbolP2_def, symbolP3_eq, mul_pow, mul_pow, hn2]
  push_cast; field_simp [hμ, hα, hlam]; ring

/-- Complex displacement amplitude $A_n = K_1 / K_2$ (`\eqref{46}`). -/
def coeffA (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ := symbolK1 P K n / symbolK2 P K n

/-- Definitional formula for `coeffA`. -/
theorem coeffA_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    coeffA P K n = symbolK1 P K n / symbolK2 P K n := by rfl

/-- Complex porosity amplitude $B_n = 1 / (b n)$ (`\eqref{1735}`₁ at $p_1(\lambda_n) = 0$). -/
def coeffB (P : PorousMedium) (n : ℕ) : ℂ := (1 : ℂ) / ((P.b : ℂ) * (n : ℂ))

/-- Definitional formula for `coeffB`. -/
theorem coeffB_def (P : PorousMedium) (n : ℕ) :
    coeffB P n = (1 : ℂ) / ((P.b : ℂ) * (n : ℂ)) := by rfl

/-- Complex temperature amplitude $C_n = -\beta n \lambda_n^2 B_n / p_3(\lambda_n)$
(`\eqref{1735}`₃). -/
def coeffC (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ :=
  -((P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffB P n) / symbolP3 P K n

/-- Definitional formula for `coeffC`. -/
theorem coeffC_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    coeffC P K n =
      -((P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffB P n) / symbolP3 P K n := by
  rfl

/-- Verification of the $3 \times 3$ algebraic symbol system (`\eqref{1735}`) satisfied by
`(coeffA P K n, coeffB P n, coeffC P K n)` for every $n \ge 1$. -/
theorem symbol_system_eq (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    symbolP1 P n * coeffA P K n - (P.b : ℂ) * (n : ℂ) * coeffB P n = -1 ∧
      -(P.b : ℂ) * (n : ℂ) * coeffA P K n + symbolP2 P n * coeffB P n -
        (P.β : ℂ) * (n : ℂ) * coeffC P K n = 0 ∧
      (P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffB P n +
        symbolP3 P K n * coeffC P K n = 0 := by
  have hb : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hb.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hbn : (P.b : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero hb hn_ne
  have hp3 : symbolP3 P K n ≠ 0 := symbolP3_ne_zero P K hn
  refine ⟨?_, ?_, ?_⟩
  · rw [symbolP1_eq_zero, zero_mul, coeffB_def, mul_one_div_cancel hbn, zero_sub]
  · rw [coeffA_def, coeffC_def, coeffB_def, symbolK1_def, symbolK2_def]
    field_simp [hb, hn_ne, hp3]; ring
  · rw [coeffC_def, mul_div_cancel₀ _ hp3]; ring

/-! ### Section 3: Explicit Mode Family in $D(\mathcal{A})$ and Imaginary-Axis Equation -/

/-- Phase-space forcing vector $F_n = (0, \rho^{-1} \sin(n \cdot), 0, 0, 0, 0) \in \mathcal{H}$
(`line 1657`). -/
def forcingMode (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : EnergySpace P K :=
  ⟨0, (1 / P.ρ) • DirichletH1.valueL (sinMode n), 0, 0, 0, 0⟩

/-- Definitional formula for `forcingMode`. -/
theorem forcingMode_def (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    forcingMode P K n = ⟨0, (1 / P.ρ) • DirichletH1.valueL (sinMode n), 0, 0, 0, 0⟩ := by rfl

@[simp] theorem forcingMode_u (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).u = 0 := by rfl
@[simp] theorem forcingMode_v (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).v = (1 / P.ρ) • DirichletH1.valueL (sinMode n) := by rfl
@[simp] theorem forcingMode_phi (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).phi = 0 := by rfl
@[simp] theorem forcingMode_psi (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).psi = 0 := by rfl
@[simp] theorem forcingMode_theta (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).theta = 0 := by rfl
@[simp] theorem forcingMode_eta (P : PorousMedium) (K : MemoryKernel) (n : ℕ) :
    (forcingMode P K n).eta = 0 := by rfl

/-- Exact squared norm $\|F_n\|_{\mathcal{H}}^2 = \pi / (2 \rho)$ for $n \ge 1$ (`line 1659`). -/
theorem norm_forcingMode_sq (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    ‖forcingMode P K n‖ ^ 2 = Real.pi / (2 * P.ρ) := by
  rw [EnergySpace.norm_sq_eq]
  simp only [forcingMode_u, forcingMode_v, forcingMode_phi, forcingMode_psi, forcingMode_theta,
    forcingMode_eta, map_zero, ZeroMemClass.coe_zero, norm_zero, inner_zero_left, sinMode_valueL]
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 P.hρ.le), mul_pow, norm_sinL2_sq hn]
  field_simp [P.hρ.ne']; ring

/-- Exact norm $\|F_n\|_{\mathcal{H}} = \sqrt{\pi / (2 \rho)}$ for $n \ge 1$ (`line 1659`). -/
theorem norm_forcingMode (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    ‖forcingMode P K n‖ = Real.sqrt (Real.pi / (2 * P.ρ)) := by
  rw [← Real.sqrt_sq (norm_nonneg (forcingMode P K n)), norm_forcingMode_sq P K hn]

private lemma integrableOn_κ_mul_cos (K : MemoryKernel) (lam : ℝ) :
    IntegrableOn (fun s ↦ K.κ s * Real.cos (lam * s)) (Ioi 0) volume := by
  refine K.hint.mono' (K.hint.aestronglyMeasurable.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K.hpos s hs.le)]
  exact mul_le_of_le_one_right (K.hpos s hs.le).le (Real.abs_cos_le_one _)

private lemma integral_κ_mul_cos_sub_one (K : MemoryKernel) (lam : ℝ) :
    ∫ s in Ioi 0, K.κ s * (Real.cos (lam * s) - 1) = (K.fourierKappa lam).re - K.gZero := by
  have heq : (fun s ↦ K.κ s * (Real.cos (lam * s) - 1)) =
      fun s ↦ K.κ s * Real.cos (lam * s) - K.κ s := by ext s; ring
  rw [heq, integral_sub (integrableOn_κ_mul_cos K lam) K.hint, ← K.fourierKappa_re, ← K.gZero_def]

private def historyFactor (P : PorousMedium) (K : MemoryKernel) (n : ℕ) : ℂ :=
  ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n)) /
    (Complex.I * (instabilityFreq P n : ℂ))

private lemma historyFactor_eq_neg_I_mul_div (P : PorousMedium) (K : MemoryKernel)
    {n : ℕ} (hn : 1 ≤ n) :
    historyFactor P K n =
      ((-Complex.I) * ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n))) /
        (instabilityFreq P n : ℂ) := by
  rw [historyFactor]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hlC : (instabilityFreq P n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (instabilityFreq_ne_zero P hn)
  field_simp [hI, hlC]; ring_nf; rw [Complex.I_sq]; ring

private lemma historyFactor_re (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (historyFactor P K n).re =
      (∫ s in Ioi 0, K.κ s * Real.sin (instabilityFreq P n * s)) / instabilityFreq P n := by
  rw [historyFactor_eq_neg_I_mul_div P K hn, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, K.fourierKappa_im]
  ring

private lemma historyFactor_im (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (historyFactor P K n).im =
      (∫ s in Ioi 0, K.κ s * (Real.cos (instabilityFreq P n * s) - 1)) / instabilityFreq P n := by
  rw [historyFactor_eq_neg_I_mul_div P K hn, Complex.div_ofReal_im, integral_κ_mul_cos_sub_one]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private def modeEtaRe (P : PorousMedium) (K : MemoryKernel) (n : ℕ) (hn : 1 ≤ n) :
    HistorySpace K :=
  (coeffC P K n).re • WeightedHistory.periodicHistoryRe K.toIsWeightedHistoryKernel
      (instabilityFreq P n) (instabilityFreq_ne_zero P hn) (sinMode n) -
    (coeffC P K n).im • WeightedHistory.periodicHistoryIm K.toIsWeightedHistoryKernel
      (instabilityFreq P n) (instabilityFreq_ne_zero P hn) (sinMode n)

private def modeEtaIm (P : PorousMedium) (K : MemoryKernel) (n : ℕ) (hn : 1 ≤ n) :
    HistorySpace K :=
  (coeffC P K n).re • WeightedHistory.periodicHistoryIm K.toIsWeightedHistoryKernel
      (instabilityFreq P n) (instabilityFreq_ne_zero P hn) (sinMode n) +
    (coeffC P K n).im • WeightedHistory.periodicHistoryRe K.toIsWeightedHistoryKernel
      (instabilityFreq P n) (instabilityFreq_ne_zero P hn) (sinMode n)

private lemma modeEta_mem_and_shift (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (hre : modeEtaRe P K n hn ∈ (historyShiftOp K).domain)
      (him : modeEtaIm P K n hn ∈ (historyShiftOp K).domain),
      -(instabilityFreq P n • modeEtaIm P K n hn) -
          historyShiftOp K ⟨modeEtaRe P K n hn, hre⟩ =
        (coeffC P K n).re • historyConstL K (sinMode n) ∧
      instabilityFreq P n • modeEtaRe P K n hn -
          historyShiftOp K ⟨modeEtaIm P K n hn, him⟩ =
        (coeffC P K n).im • historyConstL K (sinMode n) ∧
      historyIntegralL K (modeEtaRe P K n hn) =
        (coeffC P K n * historyFactor P K n).re • sinMode n ∧
      historyIntegralL K (modeEtaIm P K n hn) =
        (coeffC P K n * historyFactor P K n).im • sinMode n := by
  obtain ⟨hEre, hEim, hshift_re, hshift_im, hint_re, hint_im⟩ :=
    WeightedHistory.periodicHistory_mem_and_shift K.toIsWeightedHistoryKernel
      (instabilityFreq P n) (instabilityFreq_ne_zero P hn) (sinMode n)
  let Ere : (historyShiftOp K).domain := ⟨_, hEre⟩
  let Eim : (historyShiftOp K).domain := ⟨_, hEim⟩
  let cre := (coeffC P K n).re; let cim := (coeffC P K n).im
  let hre : modeEtaRe P K n hn ∈ (historyShiftOp K).domain :=
    (historyShiftOp K).domain.sub_mem ((historyShiftOp K).domain.smul_mem cre hEre)
      ((historyShiftOp K).domain.smul_mem cim hEim)
  let him : modeEtaIm P K n hn ∈ (historyShiftOp K).domain :=
    (historyShiftOp K).domain.add_mem ((historyShiftOp K).domain.smul_mem cre hEim)
      ((historyShiftOp K).domain.smul_mem cim hEre)
  refine ⟨hre, him, ?_, ?_, ?_, ?_⟩
  · have hT : historyShiftOp K ⟨modeEtaRe P K n hn, hre⟩ =
        cre • historyShiftOp K Ere - cim • historyShiftOp K Eim := by
      have hsub : (⟨modeEtaRe P K n hn, hre⟩ : (historyShiftOp K).domain) =
          cre • Ere - cim • Eim := Subtype.ext rfl
      rw [hsub, LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.map_smul]
    rw [hT]; dsimp only [modeEtaIm]
    have h1 := congrArg (cre • ·) hshift_re; have h2 := congrArg (cim • ·) hshift_im
    simp only [smul_sub, smul_neg, smul_zero] at h1 h2
    rw [← historyConstL_def] at h1
    calc -(instabilityFreq P n • (cre • (Eim : HistorySpace K) + cim • (Ere : HistorySpace K))) -
            (cre • historyShiftOp K Ere - cim • historyShiftOp K Eim)
        = (-(cre • (instabilityFreq P n • (Eim : HistorySpace K))) - cre • historyShiftOp K Ere) -
            (cim • (instabilityFreq P n • (Ere : HistorySpace K)) -
              cim • historyShiftOp K Eim) := by
            rw [smul_add, smul_comm (instabilityFreq P n) cre,
              smul_comm (instabilityFreq P n) cim]; abel
      _ = cre • historyConstL K (sinMode n) := by rw [h1, h2, sub_zero]
  · have hT : historyShiftOp K ⟨modeEtaIm P K n hn, him⟩ =
        cre • historyShiftOp K Eim + cim • historyShiftOp K Ere := by
      have hadd : (⟨modeEtaIm P K n hn, him⟩ : (historyShiftOp K).domain) =
          cre • Eim + cim • Ere := Subtype.ext rfl
      rw [hadd, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul]
    rw [hT]; dsimp only [modeEtaRe]
    have h1 := congrArg (cim • ·) hshift_re; have h2 := congrArg (cre • ·) hshift_im
    simp only [smul_sub, smul_neg, smul_zero] at h1 h2
    rw [← historyConstL_def] at h1
    calc instabilityFreq P n • (cre • (Ere : HistorySpace K) - cim • (Eim : HistorySpace K)) -
            (cre • historyShiftOp K Eim + cim • historyShiftOp K Ere)
        = (cre • (instabilityFreq P n • (Ere : HistorySpace K)) - cre • historyShiftOp K Eim) +
            (-(cim • (instabilityFreq P n • (Eim : HistorySpace K))) -
              cim • historyShiftOp K Ere) := by
            rw [smul_sub, smul_comm (instabilityFreq P n) cre,
              smul_comm (instabilityFreq P n) cim]; abel
      _ = cim • historyConstL K (sinMode n) := by rw [h2, zero_add, h1]
  · dsimp only [modeEtaRe]
    rw [map_sub, map_smul, map_smul, historyIntegralL_def, hint_re, hint_im,
      ← historyFactor_re P K hn, ← historyFactor_im P K hn, smul_smul, smul_smul, ← sub_smul,
      Complex.mul_re]
  · dsimp only [modeEtaIm]
    rw [map_add, map_smul, map_smul, historyIntegralL_def, hint_im, hint_re,
      ← historyFactor_re P K hn, ← historyFactor_im P K hn, smul_smul, smul_smul, ← add_smul,
      Complex.mul_im]

private def modeVec (P : PorousMedium) (K : MemoryKernel) (n : ℕ) (hn : 1 ≤ n)
    (uc vc phic psic thetac : ℝ) (eta : HistorySpace K) : EnergySpace P K :=
  ⟨uc • sinMode n, vc • sinL2 n, phic • cosMode n hn, psic • cosZeroMeanL2 n hn,
    thetac • sinL2 n, eta⟩

private lemma lowerOrder_one_smul_eq (c : ℝ) {U : Wkp volume domainZeroPi 2 2} {u w : H1ZeroPi}
    (hU : Wkp.lowerOrder 1 U = u) (hw : c • u = w) : Wkp.lowerOrder 1 (c • U) = w := by
  have hU' : Wkp.firstOrder 1 U = u := (Wkp.firstOrder_one U).trans hU
  rw [← Wkp.firstOrder_one (c • U), ← Wkp.firstOrderL_apply 1 (c • U), map_smul,
    Wkp.firstOrderL_apply 1 U, hU', hw]

private lemma lowerOrder_smul_sinModeH2 (c : ℝ) (n : ℕ) :
    Wkp.lowerOrder 1 (c • sinModeH2 n) = DirichletH1.toW1pL (c • sinMode n) :=
  lowerOrder_one_smul_eq c (sinModeH2_lowerOrder n) (DirichletH1.toW1pL.map_smul c (sinMode n)).symm

private lemma lowerOrder_smul_cosModeH2 (c : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Wkp.lowerOrder 1 (c • cosModeH2 n) = H1ZeroMean.toW1pL (c • cosMode n hn) :=
  lowerOrder_one_smul_eq c (cosModeH2_lowerOrder n hn)
    (H1ZeroMean.toW1pL.map_smul c (cosMode n hn)).symm

private lemma modeVec_mem_and_apply (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n)
    (uc vc phic psic thetac wc : ℝ) (eta : HistorySpace K)
    (hη : eta ∈ (historyShiftOp K).domain) (hw : historyIntegralL K eta = wc • sinMode n) :
    ∃ hU : modeVec P K n hn uc vc phic psic thetac eta ∈ (systemOperator P K).domain,
      (systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).u =
          (-vc) • sinMode n ∧
        (systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).v =
          ((P.μ / P.ρ) * (n : ℝ) ^ 2 * uc + (P.b / P.ρ) * (n : ℝ) * phic) • sinL2 n ∧
        (systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).phi =
          (-psic) • cosMode n hn ∧
        ((systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).psi : L2ZeroPi) =
          ((P.α / P.J) * (n : ℝ) ^ 2 * phic + (P.ξ / P.J) * phic +
            (P.b / P.J) * (n : ℝ) * uc + (P.β / P.J) * (n : ℝ) * thetac) • cosL2 n ∧
        (systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).theta =
          (-(P.β / P.c) * (n : ℝ) * psic + (1 / P.c) * (n : ℝ) ^ 2 * wc) • sinL2 n ∧
        (systemOperator P K ⟨modeVec P K n hn uc vc phic psic thetac eta, hU⟩).eta =
          -(thetac • historyConstL K (sinMode n)) - historyShiftOp K ⟨eta, hη⟩ := by
  let U := modeVec P K n hn uc vc phic psic thetac eta
  have hv₁ : DirichletH1.valueL (vc • sinMode n) = U.v := by
    rw [DirichletH1.valueL.map_smul, sinMode_valueL]; rfl
  have hΦtr : W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 Real.pi 2 (phic • cosModeH2 n)) =
      0 := by
    rw [(Wkp.derivW1pL 0 Real.pi 2).map_smul, (W1p.intervalTraceL Real.pi_pos).map_smul,
      cosModeH2_trace_deriv, smul_zero]
  have hψ₁ : H1ZeroMean.valueZeroMeanL (psic • cosMode n hn) = U.psi := by
    rw [H1ZeroMean.valueZeroMeanL.map_smul, cosMode_valueZeroMeanL]; rfl
  have hθ₁ : DirichletH1.valueL (thetac • sinMode n) = U.theta := by
    rw [DirichletH1.valueL.map_smul, sinMode_valueL]; rfl
  have hW₂ : Wkp.lowerOrder 1 (wc • sinModeH2 n) =
      DirichletH1.toW1pL (historyIntegralL K U.eta) := by
    change Wkp.lowerOrder 1 (wc • sinModeH2 n) = DirichletH1.toW1pL (historyIntegralL K eta)
    rw [hw, lowerOrder_smul_sinModeH2]
  have hU : U ∈ (systemOperator P K).domain :=
    mem_systemDomain_of_witnesses (uc • sinModeH2 n) (lowerOrder_smul_sinModeH2 uc n)
      (vc • sinMode n) hv₁ (phic • cosModeH2 n) (lowerOrder_smul_cosModeH2 phic n hn) hΦtr
      (psic • cosMode n hn) hψ₁ (thetac • sinMode n) hθ₁ hη (wc • sinModeH2 n) hW₂
  obtain ⟨hu, hv, hphi, hpsi, htheta, heta⟩ :=
    systemOperator_apply_of_witnesses (uc • sinModeH2 n) (lowerOrder_smul_sinModeH2 uc n)
      (vc • sinMode n) hv₁ (phic • cosModeH2 n) (lowerOrder_smul_cosModeH2 phic n hn)
      (psic • cosMode n hn) hψ₁ (thetac • sinMode n) hθ₁ hη (wc • sinModeH2 n) hW₂ hU
  refine ⟨hU, by rw [hu, neg_smul], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]; dsimp only [U, modeVec]
    rw [secondDerivL.map_smul, sinModeH2_secondDeriv, H1ZeroMean.gradientL.map_smul,
      cosMode_gradientL]
    simp only [smul_smul, ← sub_smul]; congr 1; ring
  · rw [hphi]; apply Subtype.ext
    exact (neg_smul psic (cosMode n hn : H1ZeroPi)).symm
  · rw [hpsi]; dsimp only [U, modeVec]
    rw [secondDerivL.map_smul, cosModeH2_secondDeriv, H1ZeroMean.valueL.map_smul, cosMode_valueL,
      DirichletH1.gradientL.map_smul, sinMode_gradientL, DirichletH1.gradientL.map_smul,
      sinMode_gradientL]
    simp only [smul_smul, ← add_smul]; congr 1; ring
  · rw [htheta, H1ZeroMean.gradientL.map_smul, cosMode_gradientL, secondDerivL.map_smul,
      sinModeH2_secondDeriv]
    simp only [smul_smul, ← sub_smul]; congr 1; ring
  · rw [heta, (historyConstL K).map_smul]; rfl

/-- Real part $U_{n,\mathrm{re}} \in D(\mathcal{A})$ of the trigonometric-history eigenmode $U_n$
(`\eqref{42'}`) for $n \ge 1$. -/
def modeRe (P : PorousMedium) (K : MemoryKernel) (n : ℕ) (hn : 1 ≤ n) :
    (systemOperator P K).domain :=
  ⟨modeVec P K n hn (coeffA P K n).re (-(instabilityFreq P n * (coeffA P K n).im))
      (coeffB P n).re (-(instabilityFreq P n * (coeffB P n).im)) (coeffC P K n).re
      (modeEtaRe P K n hn),
    (modeVec_mem_and_apply P K hn (coeffA P K n).re (-(instabilityFreq P n * (coeffA P K n).im))
      (coeffB P n).re (-(instabilityFreq P n * (coeffB P n).im)) (coeffC P K n).re
      (coeffC P K n * historyFactor P K n).re (modeEtaRe P K n hn)
      (modeEta_mem_and_shift P K hn).choose
      (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.2.2.1).choose⟩

/-- Imaginary part $U_{n,\mathrm{im}} \in D(\mathcal{A})$ of the trigonometric-history eigenmode
$U_n$ (`\eqref{42'}`) for $n \ge 1$. -/
def modeIm (P : PorousMedium) (K : MemoryKernel) (n : ℕ) (hn : 1 ≤ n) :
    (systemOperator P K).domain :=
  ⟨modeVec P K n hn (coeffA P K n).im (instabilityFreq P n * (coeffA P K n).re)
      (coeffB P n).im (instabilityFreq P n * (coeffB P n).re) (coeffC P K n).im
      (modeEtaIm P K n hn),
    (modeVec_mem_and_apply P K hn (coeffA P K n).im (instabilityFreq P n * (coeffA P K n).re)
      (coeffB P n).im (instabilityFreq P n * (coeffB P n).re) (coeffC P K n).im
      (coeffC P K n * historyFactor P K n).im (modeEtaIm P K n hn)
      (modeEta_mem_and_shift P K hn).choose_spec.choose
      (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.2.2.2).choose⟩

/-- Displacement component of `modeRe`. -/
theorem modeRe_u (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).u = (coeffA P K n).re • sinMode n := by rfl

/-- Velocity component of `modeRe`. -/
theorem modeRe_v (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).v =
      (-(instabilityFreq P n * (coeffA P K n).im)) • sinL2 n := by rfl

private lemma modeRe_phi (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).phi = (coeffB P n).re • cosMode n hn := by rfl
private lemma modeRe_psi (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).psi =
      (-(instabilityFreq P n * (coeffB P n).im)) • cosZeroMeanL2 n hn := by rfl
private lemma modeRe_theta (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).theta = (coeffC P K n).re • sinL2 n := by rfl
private lemma modeRe_eta (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeRe P K n hn : EnergySpace P K).eta = modeEtaRe P K n hn := by rfl

/-- Displacement component of `modeIm`. -/
theorem modeIm_u (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).u = (coeffA P K n).im • sinMode n := by rfl

/-- Velocity component of `modeIm`. -/
theorem modeIm_v (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).v =
      (instabilityFreq P n * (coeffA P K n).re) • sinL2 n := by rfl

private lemma modeIm_phi (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).phi = (coeffB P n).im • cosMode n hn := by rfl
private lemma modeIm_psi (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).psi =
      (instabilityFreq P n * (coeffB P n).re) • cosZeroMeanL2 n hn := by rfl
private lemma modeIm_theta (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).theta = (coeffC P K n).im • sinL2 n := by rfl
private lemma modeIm_eta (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (modeIm P K n hn : EnergySpace P K).eta = modeEtaIm P K n hn := by rfl

private lemma systemOperator_modeRe_spec (P : PorousMedium) (K : MemoryKernel)
    {n : ℕ} (hn : 1 ≤ n) :
    (systemOperator P K (modeRe P K n hn)).u =
        (-(-(instabilityFreq P n * (coeffA P K n).im))) • sinMode n ∧
      (systemOperator P K (modeRe P K n hn)).v =
        ((P.μ / P.ρ) * (n : ℝ) ^ 2 * (coeffA P K n).re +
          (P.b / P.ρ) * (n : ℝ) * (coeffB P n).re) • sinL2 n ∧
      (systemOperator P K (modeRe P K n hn)).phi =
        (-(-(instabilityFreq P n * (coeffB P n).im))) • cosMode n hn ∧
      ((systemOperator P K (modeRe P K n hn)).psi : L2ZeroPi) =
        ((P.α / P.J) * (n : ℝ) ^ 2 * (coeffB P n).re + (P.ξ / P.J) * (coeffB P n).re +
          (P.b / P.J) * (n : ℝ) * (coeffA P K n).re +
          (P.β / P.J) * (n : ℝ) * (coeffC P K n).re) • cosL2 n ∧
      (systemOperator P K (modeRe P K n hn)).theta =
        (-(P.β / P.c) * (n : ℝ) * (-(instabilityFreq P n * (coeffB P n).im)) +
          (1 / P.c) * (n : ℝ) ^ 2 * (coeffC P K n * historyFactor P K n).re) • sinL2 n ∧
      (systemOperator P K (modeRe P K n hn)).eta =
        -((coeffC P K n).re • historyConstL K (sinMode n)) -
          historyShiftOp K ⟨modeEtaRe P K n hn, (modeEta_mem_and_shift P K hn).choose⟩ :=
  (modeVec_mem_and_apply P K hn (coeffA P K n).re (-(instabilityFreq P n * (coeffA P K n).im))
    (coeffB P n).re (-(instabilityFreq P n * (coeffB P n).im)) (coeffC P K n).re
    (coeffC P K n * historyFactor P K n).re (modeEtaRe P K n hn)
    (modeEta_mem_and_shift P K hn).choose
    (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.2.2.1).choose_spec

private lemma systemOperator_modeIm_spec (P : PorousMedium) (K : MemoryKernel)
    {n : ℕ} (hn : 1 ≤ n) :
    (systemOperator P K (modeIm P K n hn)).u =
        (-(instabilityFreq P n * (coeffA P K n).re)) • sinMode n ∧
      (systemOperator P K (modeIm P K n hn)).v =
        ((P.μ / P.ρ) * (n : ℝ) ^ 2 * (coeffA P K n).im +
          (P.b / P.ρ) * (n : ℝ) * (coeffB P n).im) • sinL2 n ∧
      (systemOperator P K (modeIm P K n hn)).phi =
        (-(instabilityFreq P n * (coeffB P n).re)) • cosMode n hn ∧
      ((systemOperator P K (modeIm P K n hn)).psi : L2ZeroPi) =
        ((P.α / P.J) * (n : ℝ) ^ 2 * (coeffB P n).im + (P.ξ / P.J) * (coeffB P n).im +
          (P.b / P.J) * (n : ℝ) * (coeffA P K n).im +
          (P.β / P.J) * (n : ℝ) * (coeffC P K n).im) • cosL2 n ∧
      (systemOperator P K (modeIm P K n hn)).theta =
        (-(P.β / P.c) * (n : ℝ) * (instabilityFreq P n * (coeffB P n).re) +
          (1 / P.c) * (n : ℝ) ^ 2 * (coeffC P K n * historyFactor P K n).im) • sinL2 n ∧
      (systemOperator P K (modeIm P K n hn)).eta =
        -((coeffC P K n).im • historyConstL K (sinMode n)) -
          historyShiftOp K
            ⟨modeEtaIm P K n hn, (modeEta_mem_and_shift P K hn).choose_spec.choose⟩ :=
  (modeVec_mem_and_apply P K hn (coeffA P K n).im (instabilityFreq P n * (coeffA P K n).re)
    (coeffB P n).im (instabilityFreq P n * (coeffB P n).re) (coeffC P K n).im
    (coeffC P K n * historyFactor P K n).im (modeEtaIm P K n hn)
    (modeEta_mem_and_shift P K hn).choose_spec.choose
    (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.2.2.2).choose_spec

private lemma mul_I_freq_sq (P : PorousMedium) (n : ℕ) (z : ℂ) :
    Complex.I * (instabilityFreq P n : ℂ) * (Complex.I * (instabilityFreq P n : ℂ) * z) =
      -(instabilityFreq P n : ℂ) ^ 2 * z := by
  linear_combination (instabilityFreq P n : ℂ) ^ 2 * z * Complex.I_sq

private lemma pde_scalar_v (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    Complex.I * (instabilityFreq P n : ℂ) * (Complex.I * (instabilityFreq P n : ℂ) * coeffA P K n) +
        ((P.μ / P.ρ : ℝ) : ℂ) * (n : ℂ) ^ 2 * coeffA P K n +
        ((P.b / P.ρ : ℝ) : ℂ) * (n : ℂ) * coeffB P n = ((1 / P.ρ : ℝ) : ℂ) := by
  have hrow1 := (symbol_system_eq P K hn).1; rw [symbolP1_def] at hrow1
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ.ne'
  rw [mul_I_freq_sq]; push_cast; apply mul_left_cancel₀ hρ; field_simp [hρ]
  linear_combination -hrow1

private lemma pde_scalar_psi (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    Complex.I * (instabilityFreq P n : ℂ) * (Complex.I * (instabilityFreq P n : ℂ) * coeffB P n) +
        ((P.α / P.J : ℝ) : ℂ) * (n : ℂ) ^ 2 * coeffB P n +
        ((P.ξ / P.J : ℝ) : ℂ) * coeffB P n +
        ((P.b / P.J : ℝ) : ℂ) * (n : ℂ) * coeffA P K n +
        ((P.β / P.J : ℝ) : ℂ) * (n : ℂ) * coeffC P K n = 0 := by
  have hrow2 := (symbol_system_eq P K hn).2.1; rw [symbolP2_def] at hrow2
  have hJ : (P.J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hJ.ne'
  rw [mul_I_freq_sq]; push_cast; apply mul_left_cancel₀ hJ; field_simp [hJ]
  linear_combination -hrow2

private lemma pde_scalar_theta (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    Complex.I * (instabilityFreq P n : ℂ) * coeffC P K n -
        ((P.β / P.c : ℝ) : ℂ) * (n : ℂ) * (Complex.I * (instabilityFreq P n : ℂ) * coeffB P n) +
        ((1 / P.c : ℝ) : ℂ) * (n : ℂ) ^ 2 * (coeffC P K n * historyFactor P K n) = 0 := by
  have hrow3 := (symbol_system_eq P K hn).2.2; rw [symbolP3_def] at hrow3
  have hc : (P.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hc.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hlam : (instabilityFreq P n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (instabilityFreq_ne_zero P hn)
  have hfac : Complex.I * (instabilityFreq P n : ℂ) * historyFactor P K n =
      (K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n) :=
    mul_div_cancel₀ _ (mul_ne_zero hI hlam)
  push_cast; apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hI hc) hlam); rw [mul_zero]
  calc (Complex.I * (P.c : ℂ) * (instabilityFreq P n : ℂ)) *
        (Complex.I * (instabilityFreq P n : ℂ) * coeffC P K n -
          (P.β : ℂ) / (P.c : ℂ) * (n : ℂ) *
            (Complex.I * (instabilityFreq P n : ℂ) * coeffB P n) +
          1 / (P.c : ℂ) * (n : ℂ) ^ 2 * (coeffC P K n * historyFactor P K n))
      = Complex.I ^ 2 * (P.c : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffC P K n -
          Complex.I ^ 2 * ((P.c : ℂ) * ((P.β : ℂ) / (P.c : ℂ))) * (n : ℂ) *
            (instabilityFreq P n : ℂ) ^ 2 * coeffB P n +
          ((P.c : ℂ) * (1 / (P.c : ℂ))) * (n : ℂ) ^ 2 * coeffC P K n *
            (Complex.I * (instabilityFreq P n : ℂ) * historyFactor P K n) := by ring
    _ = -((P.c : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffC P K n) +
          (P.β : ℂ) * (n : ℂ) * (instabilityFreq P n : ℂ) ^ 2 * coeffB P n +
          (n : ℂ) ^ 2 * coeffC P K n * ((K.gZero : ℂ) - K.fourierKappa (instabilityFreq P n)) := by
          rw [Complex.I_sq, mul_div_cancel₀ _ hc, mul_one_div_cancel hc, hfac]; ring
    _ = 0 := by linear_combination hrow3

private lemma pde_v_re_im (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (-(instabilityFreq P n * (instabilityFreq P n * (coeffA P K n).re)) +
      ((P.μ / P.ρ) * (n : ℝ) ^ 2 * (coeffA P K n).re +
        (P.b / P.ρ) * (n : ℝ) * (coeffB P n).re) = 1 / P.ρ) ∧
    (instabilityFreq P n * -(instabilityFreq P n * (coeffA P K n).im) +
      ((P.μ / P.ρ) * (n : ℝ) ^ 2 * (coeffA P K n).im +
        (P.b / P.ρ) * (n : ℝ) * (coeffB P n).im) = 0) := by
  have hre := congrArg Complex.re (pde_scalar_v P K hn)
  have him := congrArg Complex.im (pde_scalar_v P K hn)
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] at hre
  simp only [sq, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] at him
  exact ⟨by linear_combination hre, by linear_combination him⟩

private lemma pde_psi_re_im (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (-(instabilityFreq P n * (instabilityFreq P n * (coeffB P n).re)) +
      ((P.α / P.J) * (n : ℝ) ^ 2 * (coeffB P n).re + (P.ξ / P.J) * (coeffB P n).re +
        (P.b / P.J) * (n : ℝ) * (coeffA P K n).re +
        (P.β / P.J) * (n : ℝ) * (coeffC P K n).re) = 0) ∧
    (instabilityFreq P n * -(instabilityFreq P n * (coeffB P n).im) +
      ((P.α / P.J) * (n : ℝ) ^ 2 * (coeffB P n).im + (P.ξ / P.J) * (coeffB P n).im +
        (P.b / P.J) * (n : ℝ) * (coeffA P K n).im +
        (P.β / P.J) * (n : ℝ) * (coeffC P K n).im) = 0) := by
  have hre := congrArg Complex.re (pde_scalar_psi P K hn)
  have him := congrArg Complex.im (pde_scalar_psi P K hn)
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.zero_re] at hre
  simp only [sq, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.zero_im] at him
  exact ⟨by linear_combination hre, by linear_combination him⟩

private lemma pde_theta_re_im (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    (-(instabilityFreq P n * (coeffC P K n).im) +
      (-(P.β / P.c) * (n : ℝ) * (-(instabilityFreq P n * (coeffB P n).im)) +
        (1 / P.c) * (n : ℝ) ^ 2 * (coeffC P K n * historyFactor P K n).re) = 0) ∧
    (instabilityFreq P n * (coeffC P K n).re +
      (-(P.β / P.c) * (n : ℝ) * (instabilityFreq P n * (coeffB P n).re) +
        (1 / P.c) * (n : ℝ) ^ 2 * (coeffC P K n * historyFactor P K n).im) = 0) := by
  have hre := congrArg Complex.re (pde_scalar_theta P K hn)
  have him := congrArg Complex.im (pde_scalar_theta P K hn)
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.zero_re] at hre
  simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.zero_im] at him
  exact ⟨by rw [Complex.mul_re]; linear_combination hre,
    by rw [Complex.mul_im]; linear_combination him⟩

/-- **Exact real-part imaginary-axis equation (`\eqref{41}`):**
$-\lambda_n U_{n,\mathrm{im}} - (-\mathcal{A} U_{n,\mathrm{re}}) = F_n$ in $\mathcal{H}$. -/
theorem mode_imag_axis_re (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    -(instabilityFreq P n • (modeIm P K n hn : EnergySpace P K)) -
        (-systemOperator P K (modeRe P K n hn)) = forcingMode P K n := by
  obtain ⟨hu, hv, hphi, hpsi, htheta, heta⟩ := systemOperator_modeRe_spec P K hn
  rw [sub_neg_eq_add]
  apply EnergySpace.ext
  · rw [EnergySpace.u_add, EnergySpace.u_neg, EnergySpace.u_smul, forcingMode_u, modeIm_u, hu,
      smul_smul, neg_neg, ← neg_smul, ← add_smul, neg_add_cancel, zero_smul]
  · rw [EnergySpace.v_add, EnergySpace.v_neg, EnergySpace.v_smul, forcingMode_v, sinMode_valueL,
      modeIm_v, hv, smul_smul, ← neg_smul, ← add_smul]
    congr 1; linear_combination (pde_v_re_im P K hn).1
  · rw [EnergySpace.phi_add, EnergySpace.phi_neg, EnergySpace.phi_smul, forcingMode_phi,
      modeIm_phi, hphi]
    apply Subtype.ext
    change -(instabilityFreq P n • ((coeffB P n).im • (cosMode n hn : H1ZeroPi))) +
        (-(-(instabilityFreq P n * (coeffB P n).im))) • (cosMode n hn : H1ZeroPi) = (0 : H1ZeroPi)
    rw [smul_smul, neg_neg, ← neg_smul, ← add_smul, neg_add_cancel, zero_smul]
  · rw [EnergySpace.psi_add, EnergySpace.psi_neg, EnergySpace.psi_smul, forcingMode_psi, modeIm_psi]
    apply Subtype.ext
    change -(instabilityFreq P n • ((instabilityFreq P n * (coeffB P n).re) •
        (cosZeroMeanL2 n hn : L2ZeroPi))) +
        ((systemOperator P K (modeRe P K n hn)).psi : L2ZeroPi) = (0 : L2ZeroPi)
    rw [coe_cosZeroMeanL2, hpsi, smul_smul, ← neg_smul, ← add_smul, ← zero_smul ℝ (cosL2 n)]
    congr 1; linear_combination (pde_psi_re_im P K hn).1
  · rw [EnergySpace.theta_add, EnergySpace.theta_neg, EnergySpace.theta_smul, forcingMode_theta,
      modeIm_theta, htheta, smul_smul, ← neg_smul, ← add_smul, ← zero_smul ℝ (sinL2 n)]
    congr 1; linear_combination (pde_theta_re_im P K hn).1
  · rw [EnergySpace.eta_add, EnergySpace.eta_neg, EnergySpace.eta_smul, forcingMode_eta, modeIm_eta,
      heta]
    have hs := (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.1
    calc -(instabilityFreq P n • modeEtaIm P K n hn) +
            (-((coeffC P K n).re • historyConstL K (sinMode n)) -
              historyShiftOp K ⟨modeEtaRe P K n hn, (modeEta_mem_and_shift P K hn).choose⟩)
        = (-(instabilityFreq P n • modeEtaIm P K n hn) -
            historyShiftOp K ⟨modeEtaRe P K n hn, (modeEta_mem_and_shift P K hn).choose⟩) -
            (coeffC P K n).re • historyConstL K (sinMode n) := by abel
      _ = 0 := by rw [hs, sub_self]

/-- **Exact imaginary-part imaginary-axis equation (`\eqref{41}`):**
$\lambda_n U_{n,\mathrm{re}} - (-\mathcal{A} U_{n,\mathrm{im}}) = 0$ in $\mathcal{H}$. -/
theorem mode_imag_axis_im (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    instabilityFreq P n • (modeRe P K n hn : EnergySpace P K) -
        (-systemOperator P K (modeIm P K n hn)) = 0 := by
  obtain ⟨hu, hv, hphi, hpsi, htheta, heta⟩ := systemOperator_modeIm_spec P K hn
  rw [sub_neg_eq_add]
  apply EnergySpace.ext
  · rw [EnergySpace.u_add, EnergySpace.u_smul, EnergySpace.u_zero, modeRe_u, hu, smul_smul,
      ← add_smul, add_neg_cancel, zero_smul]
  · rw [EnergySpace.v_add, EnergySpace.v_smul, EnergySpace.v_zero, modeRe_v, hv, smul_smul,
      ← add_smul, ← zero_smul ℝ (sinL2 n)]
    congr 1; linear_combination (pde_v_re_im P K hn).2
  · rw [EnergySpace.phi_add, EnergySpace.phi_smul, EnergySpace.phi_zero, modeRe_phi, hphi]
    apply Subtype.ext
    change instabilityFreq P n • ((coeffB P n).re • (cosMode n hn : H1ZeroPi)) +
        (-(instabilityFreq P n * (coeffB P n).re)) • (cosMode n hn : H1ZeroPi) = (0 : H1ZeroPi)
    rw [smul_smul, ← add_smul, add_neg_cancel, zero_smul]
  · rw [EnergySpace.psi_add, EnergySpace.psi_smul, EnergySpace.psi_zero, modeRe_psi]
    apply Subtype.ext
    change instabilityFreq P n • ((-(instabilityFreq P n * (coeffB P n).im)) •
        (cosZeroMeanL2 n hn : L2ZeroPi)) +
        ((systemOperator P K (modeIm P K n hn)).psi : L2ZeroPi) = (0 : L2ZeroPi)
    rw [coe_cosZeroMeanL2, hpsi, smul_smul, ← add_smul, ← zero_smul ℝ (cosL2 n)]
    congr 1; linear_combination (pde_psi_re_im P K hn).2
  · rw [EnergySpace.theta_add, EnergySpace.theta_smul, EnergySpace.theta_zero, modeRe_theta,
      htheta, smul_smul, ← add_smul, ← zero_smul ℝ (sinL2 n)]
    congr 1; linear_combination (pde_theta_re_im P K hn).2
  · rw [EnergySpace.eta_add, EnergySpace.eta_smul, EnergySpace.eta_zero, modeRe_eta, heta]
    have hs := (modeEta_mem_and_shift P K hn).choose_spec.choose_spec.2.1
    calc instabilityFreq P n • modeEtaRe P K n hn +
            (-((coeffC P K n).im • historyConstL K (sinMode n)) -
              historyShiftOp K
                ⟨modeEtaIm P K n hn, (modeEta_mem_and_shift P K hn).choose_spec.choose⟩)
        = (instabilityFreq P n • modeEtaRe P K n hn -
            historyShiftOp K
              ⟨modeEtaIm P K n hn, (modeEta_mem_and_shift P K hn).choose_spec.choose⟩) -
            (coeffC P K n).im • historyConstL K (sinMode n) := by abel
      _ = 0 := by rw [hs, sub_self]

/-- Exact constant squared residual norm
$\|-\lambda_n U_{n,\mathrm{im}} - \mathcal{B} U_{n,\mathrm{re}}\|^2 +
\|\lambda_n U_{n,\mathrm{re}} - \mathcal{B} U_{n,\mathrm{im}}\|^2 = \pi / (2 \rho)$ for $n \ge 1$.
-/
theorem norm_mode_imag_residual_sq (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    ‖-(instabilityFreq P n • (modeIm P K n hn : EnergySpace P K)) -
        (-systemOperator P K (modeRe P K n hn))‖ ^ 2 +
      ‖instabilityFreq P n • (modeRe P K n hn : EnergySpace P K) -
        (-systemOperator P K (modeIm P K n hn))‖ ^ 2 = Real.pi / (2 * P.ρ) := by
  rw [mode_imag_axis_re P K hn, mode_imag_axis_im P K hn, norm_forcingMode_sq P K hn, norm_zero,
    zero_pow two_ne_zero, add_zero]

/-! ### Section 4: Lower Bounds on Mode Norms and Four Asymptotic Divergence Cases -/

/-- Kinetic velocity lower bound (`lines 1855–1861`): for $n \ge 1$,
$\|U_{n,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{n,\mathrm{im}}\|_{\mathcal{H}}^2 \ge
(\rho \pi / 2) \lambda_n^2 \|A_n\|^2$. -/
theorem norm_mode_sq_ge_freq_mul_coeffA (P : PorousMedium) (K : MemoryKernel)
    {n : ℕ} (hn : 1 ≤ n) :
    (P.ρ * Real.pi / 2) * instabilityFreq P n ^ 2 * ‖coeffA P K n‖ ^ 2 ≤
      ‖(modeRe P K n hn : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K n hn : EnergySpace P K)‖ ^ 2 := by
  have hv_re : P.ρ * ‖(modeRe P K n hn : EnergySpace P K).v‖ ^ 2 ≤
      ‖(modeRe P K n hn : EnergySpace P K)‖ ^ 2 :=
    (le_inv_mul_iff₀ P.hρ).1 (EnergySpace.norm_v_sq_le_norm_sq _)
  have hv_im : P.ρ * ‖(modeIm P K n hn : EnergySpace P K).v‖ ^ 2 ≤
      ‖(modeIm P K n hn : EnergySpace P K)‖ ^ 2 :=
    (le_inv_mul_iff₀ P.hρ).1 (EnergySpace.norm_v_sq_le_norm_sq _)
  have hv_sum : P.ρ * ‖(modeRe P K n hn : EnergySpace P K).v‖ ^ 2 +
      P.ρ * ‖(modeIm P K n hn : EnergySpace P K).v‖ ^ 2 =
      (P.ρ * Real.pi / 2) * instabilityFreq P n ^ 2 * ‖coeffA P K n‖ ^ 2 := by
    rw [modeRe_v, modeIm_v, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, norm_sinL2_sq hn, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; ring
  linarith

/-- Schur-complement elastic displacement lower bound (`lines 1864–1868`): for $n \ge 1$,
$\|U_{n,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{n,\mathrm{im}}\|_{\mathcal{H}}^2 \ge
((\mu - b^2 / \xi) \pi / 2) n^2 \|A_n\|^2$. -/
theorem norm_mode_sq_ge_schur_mul_coeffA (P : PorousMedium) (K : MemoryKernel)
    {n : ℕ} (hn : 1 ≤ n) :
    ((P.μ - P.b ^ 2 / P.ξ) * Real.pi / 2) * (n : ℝ) ^ 2 * ‖coeffA P K n‖ ^ 2 ≤
      ‖(modeRe P K n hn : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K n hn : EnergySpace P K)‖ ^ 2 := by
  have hu_re : (P.μ - P.b ^ 2 / P.ξ) * ‖(modeRe P K n hn : EnergySpace P K).u‖ ^ 2 ≤
      ‖(modeRe P K n hn : EnergySpace P K)‖ ^ 2 :=
    (le_inv_mul_iff₀ P.mu_sub_sq_div_xi_pos).1 (EnergySpace.norm_u_sq_le_norm_sq _)
  have hu_im : (P.μ - P.b ^ 2 / P.ξ) * ‖(modeIm P K n hn : EnergySpace P K).u‖ ^ 2 ≤
      ‖(modeIm P K n hn : EnergySpace P K)‖ ^ 2 :=
    (le_inv_mul_iff₀ P.mu_sub_sq_div_xi_pos).1 (EnergySpace.norm_u_sq_le_norm_sq _)
  have hu_sum : (P.μ - P.b ^ 2 / P.ξ) * ‖(modeRe P K n hn : EnergySpace P K).u‖ ^ 2 +
      (P.μ - P.b ^ 2 / P.ξ) * ‖(modeIm P K n hn : EnergySpace P K).u‖ ^ 2 =
      ((P.μ - P.b ^ 2 / P.ξ) * Real.pi / 2) * (n : ℝ) ^ 2 * ‖coeffA P K n‖ ^ 2 := by
    rw [modeRe_u, modeIm_u, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, norm_sinMode_sq hn, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; ring
  linarith

/-- Exact rational formula for `coeffA P K n` for every $n \ge 1$ (`\eqref{46}`–`\eqref{48}`). -/
theorem coeffA_eq_rational (P : PorousMedium) (K : MemoryKernel) {n : ℕ} (hn : 1 ≤ n) :
    coeffA P K n =
      -((P.μ : ℂ) *
          ((((P.α * (P.ρ / P.μ - P.J / P.α) : ℝ) : ℂ) +
              ((P.ξ / instabilityFreq P n ^ 2 : ℝ) : ℂ)) *
            ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)) +
            ((P.ρ * P.β ^ 2 : ℝ) : ℂ))) /
        (((P.b ^ 2 * P.ρ : ℝ) : ℂ) *
          ((gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n))) := by
  rw [coeffA_def, symbolK1_eq P K hn, symbolK2_eq]
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  have hα : (P.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hα.ne'
  have hb : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hb.ne'
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ.ne'
  have hlam : (instabilityFreq P n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (instabilityFreq_ne_zero P hn)
  have hden : (gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n) ≠ 0 :=
    gammaG_add_mul_fourierKappa_ne_zero P K (instabilityFreq_pos P hn)
  push_cast; field_simp [hμ, hα, hb, hρ, hlam, hden]

private lemma tendsto_fourierKappa_instabilityFreq (P : PorousMedium) (K : MemoryKernel) :
    Tendsto (fun n : ℕ ↦ K.fourierKappa (instabilityFreq P n)) atTop (𝓝 0) :=
  K.tendsto_fourierKappa_atTop.comp (tendsto_instabilityFreq_atTop P)

private lemma tendsto_ofReal_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (f n : ℂ)) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hf).congr fun _ ↦ rfl

private lemma tendsto_xi_div_instabilityFreq_sq (P : PorousMedium) :
    Tendsto (fun n : ℕ ↦ ((P.ξ / instabilityFreq P n ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) :=
  tendsto_ofReal_zero (tendsto_const_nhds.div_atTop
    (((tendsto_instabilityFreq_atTop P).atTop_mul_atTop₀ (tendsto_instabilityFreq_atTop P)).congr
      fun n ↦ (sq (instabilityFreq P n)).symm))

private lemma tendsto_norm_mode_sq_of_tendsto_coeffA_ne_zero (P : PorousMedium) (K : MemoryKernel)
    {A : ℂ} (hA : A ≠ 0) (htend : Tendsto (coeffA P K) atTop (𝓝 A)) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop := by
  have hA_pos : 0 < ‖A‖ ^ 2 / 2 := half_pos (sq_pos_of_pos (norm_pos_iff.mpr hA))
  have ht_shift : Tendsto (fun m : ℕ ↦ ‖coeffA P K (m + 1)‖ ^ 2) atTop (𝓝 (‖A‖ ^ 2)) :=
    ((htend.comp (tendsto_add_atTop_nat 1)).norm).pow 2
  have hev : ∀ᶠ m : ℕ in atTop, ‖A‖ ^ 2 / 2 ≤ ‖coeffA P K (m + 1)‖ ^ 2 :=
    ht_shift.eventually (Ici_mem_nhds (half_lt_self (sq_pos_of_pos (norm_pos_iff.mpr hA))))
  have hfreq_shift : Tendsto (fun m : ℕ ↦ instabilityFreq P (m + 1)) atTop atTop :=
    (tendsto_instabilityFreq_atTop P).comp (tendsto_add_atTop_nat 1)
  have hfreq_sq : Tendsto (fun m : ℕ ↦ instabilityFreq P (m + 1) ^ 2) atTop atTop :=
    (hfreq_shift.atTop_mul_atTop₀ hfreq_shift).congr fun m ↦ (sq _).symm
  have hc_pos : 0 < (P.ρ * Real.pi / 2) * (‖A‖ ^ 2 / 2) :=
    mul_pos (div_pos (mul_pos P.hρ Real.pi_pos) two_pos) hA_pos
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc_pos hfreq_sq)
  filter_upwards [hev] with m hm
  have h1 := norm_mode_sq_ge_freq_mul_coeffA P K (Nat.succ_pos m)
  have hnn : 0 ≤ (P.ρ * Real.pi / 2) * instabilityFreq P (m + 1) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg P.hρ.le Real.pi_pos.le) zero_le_two) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hm hnn]

private lemma tendsto_norm_mode_sq_of_tendsto_norm_coeffA_atTop
    (P : PorousMedium) (K : MemoryKernel)
    (htend : Tendsto (fun n : ℕ ↦ ‖coeffA P K n‖) atTop atTop) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop := by
  have ht_shift : Tendsto (fun m : ℕ ↦ ‖coeffA P K (m + 1)‖) atTop atTop :=
    htend.comp (tendsto_add_atTop_nat 1)
  have ht_sq : Tendsto (fun m : ℕ ↦ ‖coeffA P K (m + 1)‖ ^ 2) atTop atTop :=
    (ht_shift.atTop_mul_atTop₀ ht_shift).congr fun m ↦ (sq _).symm
  have hc_pos : 0 < (P.μ - P.b ^ 2 / P.ξ) * Real.pi / 2 :=
    div_pos (mul_pos P.mu_sub_sq_div_xi_pos Real.pi_pos) two_pos
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc_pos ht_sq)
  filter_upwards with m
  have h1 := norm_mode_sq_ge_schur_mul_coeffA P K (Nat.succ_pos m)
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hnn : 0 ≤ ((P.μ - P.b ^ 2 / P.ξ) * Real.pi / 2) * ‖coeffA P K (m + 1)‖ ^ 2 :=
    mul_nonneg hc_pos.le (sq_nonneg _)
  nlinarith

/-- General limit of `coeffA P K` when $\gamma_g \neq 0$:
$A_n \to -\alpha \mu \chi_g / (b^2 \rho)$. -/
theorem tendsto_coeffA_of_gammaG_ne_zero (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K ≠ 0) :
    Tendsto (coeffA P K) atTop
      (𝓝 (-((P.α * P.μ * chiG P K : ℝ) : ℂ) / ((P.b ^ 2 * P.ρ : ℝ) : ℂ))) := by
  let D : ℕ → ℂ := fun n ↦ (gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa (instabilityFreq P n)
  let cΔ : ℂ := ((P.α * (P.ρ / P.μ - P.J / P.α) : ℝ) : ℂ)
  let cβ : ℂ := ((P.ρ * P.β ^ 2 : ℝ) : ℂ)
  let cb : ℂ := ((P.b ^ 2 * P.ρ : ℝ) : ℂ)
  have ht_k : Tendsto D atTop (𝓝 (gammaG P K : ℂ)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_fourierKappa_instabilityFreq P K).const_mul (P.ρ : ℂ))
  have ht_num : Tendsto (fun n : ℕ ↦ -((P.μ : ℂ) *
      ((cΔ + ((P.ξ / instabilityFreq P n ^ 2 : ℝ) : ℂ)) * D n + cβ)))
      atTop (𝓝 (-((P.μ : ℂ) * ((cΔ + 0) * (gammaG P K : ℂ) + cβ)))) :=
    (((tendsto_const_nhds.add (tendsto_xi_div_instabilityFreq_sq P)).mul ht_k).add
      tendsto_const_nhds).const_mul (P.μ : ℂ) |>.neg
  have hbρ : cb ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos P.hb) P.hρ).ne'
  have hγC : (gammaG P K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have ht_div := ht_num.div (ht_k.const_mul cb) (mul_ne_zero hbρ hγC)
  have hlim_eq : (-((P.μ : ℂ) * ((cΔ + 0) * (gammaG P K : ℂ) + cβ))) / (cb * (gammaG P K : ℂ)) =
      -((P.α * P.μ * chiG P K : ℝ) : ℂ) / cb := by
    dsimp only [cΔ, cβ, cb]; rw [chiG_def]
    have hα : (P.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hα.ne'
    push_cast; field_simp [hα, hγC, hbρ]; ring
  rw [hlim_eq] at ht_div
  refine ht_div.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (coeffA_eq_rational P K hn).symm

/-- **Case 1 (`lines 1812–1819`):** if $\rho / \mu - J / \alpha = 0$ and $\gamma_g \neq 0$, then
$A_n \to -(\beta^2 \mu) / (b^2 \gamma_g) \neq 0$. -/
theorem tendsto_coeffA_case1 (P : PorousMedium) (K : MemoryKernel)
    (hΔ : P.ρ / P.μ - P.J / P.α = 0) (hγ : gammaG P K ≠ 0) :
    Tendsto (coeffA P K) atTop (𝓝 (-(P.β ^ 2 * P.μ : ℂ) / (P.b ^ 2 * gammaG P K))) ∧
      (-(P.β ^ 2 * P.μ : ℂ) / (P.b ^ 2 * gammaG P K) : ℂ) ≠ 0 := by
  have ht := tendsto_coeffA_of_gammaG_ne_zero P K hγ
  have hlim_eq : -((P.α * P.μ * chiG P K : ℝ) : ℂ) / ((P.b ^ 2 * P.ρ : ℝ) : ℂ) =
      -(P.β ^ 2 * P.μ : ℂ) / (P.b ^ 2 * gammaG P K) := by
    rw [chiG_def, hΔ, zero_add]
    have hα : (P.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hα.ne'
    have hγC : (gammaG P K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    have hb : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hb.ne'
    have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ.ne'
    push_cast; field_simp [hα, hγC, hb, hρ]
  rw [hlim_eq] at ht
  refine ⟨ht, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hβ)) (Complex.ofReal_ne_zero.mpr P.hμ.ne')))
    (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hb.ne'))
      (Complex.ofReal_ne_zero.mpr hγ))⟩

/-- **Case 1 mode-norm divergence (`lines 1812–1819`, `1854–1861`):** when
$\rho / \mu - J / \alpha = 0$ and $\gamma_g \neq 0$,
$\|U_{m+1,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{m+1,\mathrm{im}}\|_{\mathcal{H}}^2 \to \infty$. -/
theorem tendsto_norm_mode_sq_case1 (P : PorousMedium) (K : MemoryKernel)
    (hΔ : P.ρ / P.μ - P.J / P.α = 0) (hγ : gammaG P K ≠ 0) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop := by
  obtain ⟨ht, hne⟩ := tendsto_coeffA_case1 P K hΔ hγ
  exact tendsto_norm_mode_sq_of_tendsto_coeffA_ne_zero P K hne ht

/-- Exact three-term decomposition of `coeffA P K n` when $\gamma_g = 0$ and $n \ge 1$:
$A_n = -\alpha \mu (\rho / \mu - J / \alpha) / (b^2 \rho) - \xi / (b^2 n^2) -
\beta^2 \mu / (b^2 \rho \widehat{\kappa}(\lambda_n))$. -/
theorem coeffA_eq_of_gammaG_eq_zero (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K = 0) {n : ℕ} (hn : 1 ≤ n) :
    coeffA P K n =
      -((P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℝ) : ℂ) / ((P.b ^ 2 * P.ρ : ℝ) : ℂ) -
        (P.ξ : ℂ) / ((P.b : ℂ) ^ 2 * (n : ℂ) ^ 2) -
        ((P.β ^ 2 * P.μ : ℝ) : ℂ) /
          (((P.b ^ 2 * P.ρ : ℝ) : ℂ) * K.fourierKappa (instabilityFreq P n)) := by
  rw [coeffA_eq_rational P K hn, hγ]
  have hb : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hb.ne'
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ.ne'
  have hμ : (P.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hμ.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hfk : K.fourierKappa (instabilityFreq P n) ≠ 0 :=
    K.fourierKappa_ne_zero_of_pos (instabilityFreq_pos P hn)
  have hdisp : (instabilityFreq P n : ℂ) ^ 2 = (P.μ : ℂ) / (P.ρ : ℂ) * (n : ℂ) ^ 2 := by
    simpa using congrArg Complex.ofReal (instabilityFreq_sq P n)
  push_cast; rw [zero_add, hdisp]; field_simp [hb, hρ, hμ, hn_ne, hfk]; ring

private lemma tendsto_coeffA_bounded_part_of_gammaG_eq_zero (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K = 0) :
    Tendsto
      (fun n : ℕ ↦ coeffA P K n +
        ((P.β ^ 2 * P.μ : ℝ) : ℂ) /
          (((P.b ^ 2 * P.ρ : ℝ) : ℂ) * K.fourierKappa (instabilityFreq P n)))
      atTop (𝓝 (-(P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℂ) / (P.b ^ 2 * P.ρ))) := by
  have hn_sq : Tendsto (fun n : ℕ ↦ (P.b ^ 2 : ℝ) * (n : ℝ) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (sq_pos_of_pos P.hb)
      ((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop).congr
        fun n ↦ (sq (n : ℝ)).symm)
  have ht_rem : Tendsto (fun n : ℕ ↦ (P.ξ : ℂ) / ((P.b : ℂ) ^ 2 * (n : ℂ) ^ 2)) atTop (𝓝 0) :=
    (tendsto_ofReal_zero ((tendsto_const_nhds (x := P.ξ)).div_atTop hn_sq)).congr
      fun n ↦ by push_cast; rfl
  let A₀ : ℂ := -(P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℂ) / (P.b ^ 2 * P.ρ)
  have ht_sub : Tendsto (fun n : ℕ ↦ A₀ - (P.ξ : ℂ) / ((P.b : ℂ) ^ 2 * (n : ℂ) ^ 2))
      atTop (𝓝 A₀) := by simpa using tendsto_const_nhds.sub ht_rem
  refine ht_sub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [coeffA_eq_of_gammaG_eq_zero P K hγ hn]; dsimp only [A₀]; push_cast; ring

/-- **Case 2 bounded-part limit (`lines 1821–1825`):** when $\rho / \mu - J / \alpha \neq 0$ and
$\gamma_g = 0$, subtracting the divergent coupling term
$-\beta^2 \mu / (b^2 \rho \widehat{\kappa}(\lambda_n))$ from $A_n$ yields the nonzero limit
$-\alpha \mu (\rho / \mu - J / \alpha) / (b^2 \rho)$. -/
theorem tendsto_coeffA_bounded_part_case2 (P : PorousMedium) (K : MemoryKernel)
    (hΔ : P.ρ / P.μ - P.J / P.α ≠ 0) (hγ : gammaG P K = 0) :
    Tendsto
        (fun n : ℕ ↦ coeffA P K n +
          ((P.β ^ 2 * P.μ : ℝ) : ℂ) /
            (((P.b ^ 2 * P.ρ : ℝ) : ℂ) * K.fourierKappa (instabilityFreq P n)))
        atTop (𝓝 (-(P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℂ) / (P.b ^ 2 * P.ρ))) ∧
      (-(P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℂ) / (P.b ^ 2 * P.ρ) : ℂ) ≠ 0 := by
  have hΔC : ((P.ρ : ℂ) / (P.μ : ℂ) - (P.J : ℂ) / (P.α : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hΔ
  exact ⟨tendsto_coeffA_bounded_part_of_gammaG_eq_zero P K hγ,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hα.ne') (Complex.ofReal_ne_zero.mpr P.hμ.ne'))
      hΔC)) (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hb.ne'))
        (Complex.ofReal_ne_zero.mpr P.hρ.ne'))⟩

/-- General norm divergence $\|A_n\| \to \infty$ whenever $\gamma_g = 0$ (covering both Case 2 and
Case 3). -/
theorem tendsto_norm_coeffA_of_gammaG_eq_zero (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K = 0) :
    Tendsto (fun n : ℕ ↦ ‖coeffA P K n‖) atTop atTop := by
  let A₀ : ℂ := -(P.α * P.μ * (P.ρ / P.μ - P.J / P.α) : ℂ) / (P.b ^ 2 * P.ρ)
  let S : ℕ → ℂ := fun n ↦ ((P.β ^ 2 * P.μ : ℝ) : ℂ) /
    (((P.b ^ 2 * P.ρ : ℝ) : ℂ) * K.fourierKappa (instabilityFreq P n))
  have hev_bdd : ∀ᶠ n : ℕ in atTop, ‖coeffA P K n + S n‖ ≤ ‖A₀‖ + 1 :=
    (tendsto_coeffA_bounded_part_of_gammaG_eq_zero P K hγ).norm.eventually
      (Iic_mem_nhds (lt_add_one ‖A₀‖))
  have ht_fk_pos : Tendsto (fun n : ℕ ↦ ‖K.fourierKappa (instabilityFreq P n)‖)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_fourierKappa_instabilityFreq P K)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact norm_pos_iff.mpr (K.fourierKappa_ne_zero_of_pos (instabilityFreq_pos P hn))
  let c₀ : ℝ := (P.β ^ 2 * P.μ) / (P.b ^ 2 * P.ρ)
  have hc₀ : 0 < c₀ :=
    div_pos (mul_pos (sq_pos_of_ne_zero P.hβ) P.hμ) (mul_pos (sq_pos_of_pos P.hb) P.hρ)
  have ht_S_norm : Tendsto (fun n : ℕ ↦ ‖S n‖) atTop atTop := by
    refine (Tendsto.const_mul_atTop hc₀ ht_fk_pos.inv_tendsto_nhdsGT_zero).congr fun n ↦ ?_
    dsimp only [S, c₀, Pi.inv_apply]
    rw [norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg P.β) P.hμ.le), Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (sq_pos_of_pos P.hb) P.hρ).le]
    ring
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-(‖A₀‖ + 1)) ht_S_norm)
  filter_upwards [hev_bdd] with n hbdd
  have htri : ‖S n‖ ≤ ‖coeffA P K n + S n‖ + ‖coeffA P K n‖ := by
    calc ‖S n‖ = ‖(coeffA P K n + S n) - coeffA P K n‖ := by abel_nf
      _ ≤ ‖coeffA P K n + S n‖ + ‖coeffA P K n‖ := norm_sub_le _ _
  linarith

/-- **Case 2 amplitude divergence (`lines 1821–1825`):** when $\rho / \mu - J / \alpha \neq 0$ and
$\gamma_g = 0$, $\|A_n\| \to \infty$. -/
theorem tendsto_norm_coeffA_case2 (P : PorousMedium) (K : MemoryKernel)
    (_hΔ : P.ρ / P.μ - P.J / P.α ≠ 0) (hγ : gammaG P K = 0) :
    Tendsto (fun n : ℕ ↦ ‖coeffA P K n‖) atTop atTop :=
  tendsto_norm_coeffA_of_gammaG_eq_zero P K hγ

/-- **Case 2 mode-norm divergence (`lines 1821–1825`, `1864–1868`):** when
$\rho / \mu - J / \alpha \neq 0$ and $\gamma_g = 0$,
$\|U_{m+1,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{m+1,\mathrm{im}}\|_{\mathcal{H}}^2 \to \infty$. -/
theorem tendsto_norm_mode_sq_case2 (P : PorousMedium) (K : MemoryKernel)
    (hΔ : P.ρ / P.μ - P.J / P.α ≠ 0) (hγ : gammaG P K = 0) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop :=
  tendsto_norm_mode_sq_of_tendsto_norm_coeffA_atTop P K (tendsto_norm_coeffA_case2 P K hΔ hγ)

/-- **Case 3 amplitude divergence (`lines 1826–1839`):** when $\gamma_g = 0$ and
$\rho / \mu - J / \alpha = 0$, $\|A_n\| \to \infty$. -/
theorem tendsto_norm_coeffA_case3 (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K = 0) (_hΔ : P.ρ / P.μ - P.J / P.α = 0) :
    Tendsto (fun n : ℕ ↦ ‖coeffA P K n‖) atTop atTop :=
  tendsto_norm_coeffA_of_gammaG_eq_zero P K hγ

/-- **Case 3 mode-norm divergence (`lines 1826–1839`, `1864–1868`):** when $\gamma_g = 0$ and
$\rho / \mu - J / \alpha = 0$,
$\|U_{m+1,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{m+1,\mathrm{im}}\|_{\mathcal{H}}^2 \to \infty$. -/
theorem tendsto_norm_mode_sq_case3 (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K = 0) (hΔ : P.ρ / P.μ - P.J / P.α = 0) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop :=
  tendsto_norm_mode_sq_of_tendsto_norm_coeffA_atTop P K (tendsto_norm_coeffA_case3 P K hγ hΔ)

/-- **Case 4 (`lines 1840–1850`):** when $\gamma_g \neq 0$ and $\chi_g \neq 0$,
$A_n \to -(\alpha \mu \chi_g) / (b^2 \rho) \neq 0$. -/
theorem tendsto_coeffA_case4 (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K ≠ 0) :
    Tendsto (coeffA P K) atTop (𝓝 (-(P.α * P.μ * chiG P K : ℂ) / (P.b ^ 2 * P.ρ))) ∧
      (-(P.α * P.μ * chiG P K : ℂ) / (P.b ^ 2 * P.ρ) : ℂ) ≠ 0 := by
  have ht := tendsto_coeffA_of_gammaG_ne_zero P K hγ
  have hcast : -((P.α * P.μ * chiG P K : ℝ) : ℂ) / ((P.b ^ 2 * P.ρ : ℝ) : ℂ) =
      -(P.α * P.μ * chiG P K : ℂ) / (P.b ^ 2 * P.ρ) := by push_cast; ring
  rw [hcast] at ht
  refine ⟨ht, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hα.ne') (Complex.ofReal_ne_zero.mpr P.hμ.ne'))
    (Complex.ofReal_ne_zero.mpr hχ)))
    (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hb.ne'))
      (Complex.ofReal_ne_zero.mpr P.hρ.ne'))⟩

/-- **Case 4 mode-norm divergence (`lines 1840–1850`, `1854–1861`):** when $\gamma_g \neq 0$ and
$\chi_g \neq 0$,
$\|U_{m+1,\mathrm{re}}\|_{\mathcal{H}}^2 + \|U_{m+1,\mathrm{im}}\|_{\mathcal{H}}^2 \to \infty$. -/
theorem tendsto_norm_mode_sq_case4 (P : PorousMedium) (K : MemoryKernel)
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K ≠ 0) :
    Tendsto (fun m : ℕ ↦
      ‖(modeRe P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2 +
        ‖(modeIm P K (m + 1) (Nat.succ_pos m) : EnergySpace P K)‖ ^ 2) atTop atTop := by
  obtain ⟨ht, hne⟩ := tendsto_coeffA_case4 P K hγ hχ
  exact tendsto_norm_mode_sq_of_tendsto_coeffA_ne_zero P K hne ht

/-! ### Section 5: Theorem `\ref{TH4}` (Lack of Exponential Stability) and Concrete Witnesses -/

/-- Logical equivalence between `gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0)` and
`gammaG P K = 0 ∨ chiG P K ≠ 0`. -/
theorem instability_cond_iff (P : PorousMedium) (K : MemoryKernel) :
    (gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0)) ↔
      (gammaG P K = 0 ∨ chiG P K ≠ 0) := by
  by_cases hγ : gammaG P K = 0 <;> simp [hγ]

/-- **Theorem `\ref{TH4}` (`lines 1639–1643`):** whenever $\gamma_g = 0$, or $\gamma_g \neq 0$ and
$\chi_g \neq 0$, the porous thermoelastic contraction semigroup $S(t) = e^{-t \mathcal{A}}$ on
$\mathcal{H}$ is **not** uniformly exponentially stable. -/
theorem not_solutionSemigroup_isUniformlyExponentiallyStable
    (P : PorousMedium) (K : MemoryKernel)
    (h : gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0)) :
    ¬ (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  have htend : Tendsto (fun m : ℕ ↦
      ‖(toGeneratorDomain P K (modeRe P K (m + 1) (Nat.succ_pos m)) : EnergySpace P K)‖ ^ 2 +
        ‖(toGeneratorDomain P K (modeIm P K (m + 1) (Nat.succ_pos m)) : EnergySpace P K)‖ ^ 2)
      atTop atTop := by
    simp only [coe_toGeneratorDomain]
    rcases h with hγ0 | ⟨hγ, hχ⟩
    · by_cases hΔ : P.ρ / P.μ - P.J / P.α = 0
      · exact tendsto_norm_mode_sq_case3 P K hγ0 hΔ
      · exact tendsto_norm_mode_sq_case2 P K hΔ hγ0
    · exact tendsto_norm_mode_sq_case4 P K hγ hχ
  refine (solutionSemigroup P K).not_isUniformlyExponentiallyStable_of_unbounded_imag_seq
    (fun m ↦ instabilityFreq P (m + 1))
    (fun m ↦ toGeneratorDomain P K (modeRe P K (m + 1) (Nat.succ_pos m)))
    (fun m ↦ toGeneratorDomain P K (modeIm P K (m + 1) (Nat.succ_pos m)))
    (Real.pi / (2 * P.ρ)) (fun m ↦ ?_) htend
  simp only [coe_toGeneratorDomain, generator_toGeneratorDomain]
  exact (norm_mode_imag_residual_sq P K (Nat.succ_pos m)).le

/-- Equivalent disjunction form of **Theorem `\ref{TH4}`** (`line 1635`): if $\gamma_g = 0$ or
$\chi_g \neq 0$, then `solutionSemigroup P K` is not uniformly exponentially stable. -/
theorem not_solutionSemigroup_isUniformlyExponentiallyStable_of_or
    (P : PorousMedium) (K : MemoryKernel) (h : gammaG P K = 0 ∨ chiG P K ≠ 0) :
    ¬ (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  not_solutionSemigroup_isUniformlyExponentiallyStable P K ((instability_cond_iff P K).mpr h)

private lemma sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hle := sq_le_sq.mp h; rwa [abs_of_nonneg ha, abs_of_nonneg hb] at hle

/-- Equivalence between semigroup uniform exponential stability and uniform exponential decay of
the normalized phase-space energy `energy`. -/
theorem solutionSemigroup_isUniformlyExponentiallyStable_iff_energy_decay
    (P : PorousMedium) (K : MemoryKernel) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
        energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
          M * energy U₀ * Real.exp (-ω * t) := by
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  rw [S.isUniformlyExponentiallyStable_iff]
  constructor
  · rintro ⟨ε, hε, M, hb⟩
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
    refine ⟨M ^ 2, sq_pos_of_pos hM_pos, 2 * ε, mul_pos two_pos hε, fun U₀ t ht ↦ ?_⟩
    have hnorm : ‖S.realOperator t U₀‖ ≤ (M * Real.exp (-ε * t)) * ‖U₀‖ :=
      ((S.realOperator t).le_opNorm U₀).trans
        (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg U₀))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hexp_sq : Real.exp (-ε * t) ^ 2 = Real.exp (-(2 * ε) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [energy_def, energy_def]
    calc (1 / 2 : ℝ) * ‖S.realOperator t U₀‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((M * Real.exp (-ε * t)) * ‖U₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = M ^ 2 * ((1 / 2 : ℝ) * ‖U₀‖ ^ 2) * Real.exp (-(2 * ε) * t) := by rw [← hexp_sq]; ring
  · rintro ⟨M, hM, ω, hω, hdec⟩
    let M₁ : ℝ := max (Real.sqrt M) 1
    have hM₁ : 1 ≤ M₁ := le_max_right _ _
    have hM_le : M ≤ M₁ ^ 2 := by
      calc M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM.le).symm
        _ ≤ M₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg M) (le_max_left _ _) 2
    refine ⟨ω / 2, half_pos hω, M₁, S.hasGrowthBound_of_bound hM₁ fun t ht ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U₀ ↦ ?_
    have hd := hdec U₀ t ht; rw [energy_def, energy_def] at hd
    have hsq1 : ‖S.realOperator t U₀‖ ^ 2 ≤ M * ‖U₀‖ ^ 2 * Real.exp (-ω * t) := by linarith
    have hexp_sq : Real.exp (-ω * t) = Real.exp (-(ω / 2) * t) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : ‖S.realOperator t U₀‖ ^ 2 ≤ (M₁ * Real.exp (-(ω / 2) * t) * ‖U₀‖) ^ 2 := by
      calc ‖S.realOperator t U₀‖ ^ 2
          ≤ M₁ ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-ω * t) :=
            hsq1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM_le (sq_nonneg ‖U₀‖)) (Real.exp_pos _).le)
        _ = (M₁ * Real.exp (-(ω / 2) * t) * ‖U₀‖) ^ 2 := by rw [hexp_sq]; ring
    exact sq_le_sq_nonneg (norm_nonneg _) (by positivity) hsq2

/-- Equivalence between semigroup uniform exponential stability and uniform exponential decay of
`paperEnergy` (`\eqref{e}`). -/
theorem solutionSemigroup_isUniformlyExponentiallyStable_iff_paperEnergy_decay
    (P : PorousMedium) (K : MemoryKernel) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
        paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
          M * paperEnergy U₀ * Real.exp (-ω * t) := by
  rw [solutionSemigroup_isUniformlyExponentiallyStable_iff_energy_decay]
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  refine ⟨fun ⟨M, hM, ω, hω, hdec⟩ ↦ ⟨2 * M, mul_pos two_pos hM, ω, hω, fun U₀ t ht ↦ ?_⟩,
    fun ⟨M, hM, ω, hω, hdec⟩ ↦ ⟨2 * M, mul_pos two_pos hM, ω, hω, fun U₀ t ht ↦ ?_⟩⟩
  · have h1 := (paperEnergy_le_two_mul_energy (S.realOperator t U₀)).trans
      (mul_le_mul_of_nonneg_left (hdec U₀ t ht) two_pos.le)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (energy_le_paperEnergy U₀) hM.le) (Real.exp_pos (-ω * t)).le
    linarith
  · have h1 := (energy_le_paperEnergy (S.realOperator t U₀)).trans (hdec U₀ t ht)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (paperEnergy_le_two_mul_energy U₀) hM.le)
      (Real.exp_pos (-ω * t)).le
    linarith

/-- **Theorem `\ref{TH4}` (`energy` formulation):** whenever $\gamma_g = 0$, or $\gamma_g \neq 0$
and $\chi_g \neq 0$, there do not exist $M > 0$ and $\omega > 0$ giving uniform exponential decay
of `energy`. -/
theorem not_exists_uniform_energy_exponential_decay
    (P : PorousMedium) (K : MemoryKernel)
    (h : gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0)) :
    ¬ ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * energy U₀ * Real.exp (-ω * t) := by
  rw [← solutionSemigroup_isUniformlyExponentiallyStable_iff_energy_decay]
  exact not_solutionSemigroup_isUniformlyExponentiallyStable P K h

/-- Equivalent `gammaG = 0 ∨ chiG ≠ 0` form of `not_exists_uniform_energy_exponential_decay`. -/
theorem not_exists_uniform_energy_exponential_decay_of_or
    (P : PorousMedium) (K : MemoryKernel) (h : gammaG P K = 0 ∨ chiG P K ≠ 0) :
    ¬ ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * energy U₀ * Real.exp (-ω * t) :=
  not_exists_uniform_energy_exponential_decay P K ((instability_cond_iff P K).mpr h)

/-- **Theorem `\ref{TH4}` (`paperEnergy` formulation):** whenever $\gamma_g = 0$, or
$\gamma_g \neq 0$ and $\chi_g \neq 0$, there do not exist $M > 0$ and $\omega > 0$ giving uniform
exponential decay of `paperEnergy`. -/
theorem not_exists_uniform_paperEnergy_exponential_decay
    (P : PorousMedium) (K : MemoryKernel)
    (h : gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0)) :
    ¬ ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * paperEnergy U₀ * Real.exp (-ω * t) := by
  rw [← solutionSemigroup_isUniformlyExponentiallyStable_iff_paperEnergy_decay]
  exact not_solutionSemigroup_isUniformlyExponentiallyStable P K h

/-- Equivalent `gammaG = 0 ∨ chiG ≠ 0` form of `not_exists_uniform_paperEnergy_exponential_decay`.
-/
theorem not_exists_uniform_paperEnergy_exponential_decay_of_or
    (P : PorousMedium) (K : MemoryKernel) (h : gammaG P K = 0 ∨ chiG P K ≠ 0) :
    ¬ ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * paperEnergy U₀ * Real.exp (-ω * t) :=
  not_exists_uniform_paperEnergy_exponential_decay P K ((instability_cond_iff P K).mpr h)

/-- Concrete non-vacuity witness for the critical regime $\gamma_g = 0$: the porous thermoelastic
semigroup on `(gammaZeroMedium, expMemoryKernel)` is not uniformly exponentially stable. -/
theorem not_gammaZeroMedium_isUniformlyExponentiallyStable :
    ¬ StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (solutionSemigroup gammaZeroMedium expMemoryKernel).toStronglyContinuousSemigroup :=
  not_solutionSemigroup_isUniformlyExponentiallyStable gammaZeroMedium expMemoryKernel
    (Or.inl gammaG_gammaZeroMedium)

/-- Concrete non-vacuity witness for the mismatched-speed regime $\gamma_g \neq 0 \land
\chi_g \neq 0$: the porous thermoelastic semigroup on `(chiNeZeroMedium, expMemoryKernel)` is not
uniformly exponentially stable. -/
theorem not_chiNeZeroMedium_isUniformlyExponentiallyStable :
    ¬ StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (solutionSemigroup chiNeZeroMedium expMemoryKernel).toStronglyContinuousSemigroup :=
  not_solutionSemigroup_isUniformlyExponentiallyStable chiNeZeroMedium expMemoryKernel
    (Or.inr ⟨by simp, by simp⟩)

end Papers.arxiv_2307_04697

end
