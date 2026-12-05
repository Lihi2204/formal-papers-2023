module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14518.HomoclinicCoding

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Secondary Homoclinic U-Curves and Critical-Zero Curves

Formalization of the analytical organization of secondary homoclinic U-curves in the
small- and large-splitting regimes and the critical-zero curves $\gamma_b$ studied in
Carter Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps
with orbits homoclinic to a saddle-focus* (`arXiv:2307.14518v1`).

## Main declarations

- `Papers.arxiv_2307_14518.secondaryHomoclinicRho`,
  `Papers.arxiv_2307_14518.not_isHomoclinicOrbit_two_of_one_lt_rho`,
  `Papers.arxiv_2307_14518.isHomoclinicOrbit_two_iff_secondaryHomoclinicRho`,
  `Papers.arxiv_2307_14518.secondaryHomoclinicRho_le_one`,
  `Papers.arxiv_2307_14518.secondaryHomoclinicRho_eq_one_iff`,
  `Papers.arxiv_2307_14518.secondaryPeakMu`,
  `Papers.arxiv_2307_14518.tendsto_secondaryPeakMu_atTop`,
  `Papers.arxiv_2307_14518.isHomoclinicOrbit_two_secondaryPeakMu`,
  `Papers.arxiv_2307_14518.one_le_of_isHomoclinicOrbit_two_of_one_lt_abs`,
  `Papers.arxiv_2307_14518.isHomoclinicOrbit_two_iff_secondaryHomoclinicRho_of_one_lt`:
  analytical organization of secondary homoclinic U-curves, absence of secondary homoclinic
  bifurcations for $\rho > 1$ when $0 < |\mu| < 1$, countable accumulation of $\rho = 1$
  tangency peaks at $\mu = 0$, and orientation reversal to $\rho \ge 1$ for $|\mu| > 1$.
- `Papers.arxiv_2307_14518.criticalPoint`,
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap_criticalPoint`,
  `Papers.arxiv_2307_14518.gammaBMagnitude`, `Papers.arxiv_2307_14518.gammaBFirst`,
  `Papers.arxiv_2307_14518.critical_zero_gammaBFirst`,
  `Papers.arxiv_2307_14518.gammaBFirst_pos_of_even`,
  `Papers.arxiv_2307_14518.gammaBFirst_neg_of_odd`,
  `Papers.arxiv_2307_14518.saddleFocusMap_criticalPoint`,
  `Papers.arxiv_2307_14518.gammaBSecondX2`,
  `Papers.arxiv_2307_14518.saddleFocusMap_criticalPoint_second_eq_zero_iff`,
  `Papers.arxiv_2307_14518.paperGammaBSecondX2`,
  `Papers.arxiv_2307_14518.exists_critical_second_zero_not_paperGammaBSecond`: critical points
  and critical-zero curves $\gamma_b$ for the first and second iterates of the saddle-focus map.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Secondary homoclinic U-curves in the $(\rho, \mu)$-plane, Shilnikov exclusivity ($\rho \le 1$)
  for $0 < |\mu| < 1$, accumulation of $\rho = 1$ peaks as $\mu \to 0^+$, and orientation reversal
  for $|\mu| > 1$ (Section II.C, lines 238–262): `secondaryHomoclinicRho`,
  `not_isHomoclinicOrbit_two_of_one_lt_rho`, `isHomoclinicOrbit_two_iff_secondaryHomoclinicRho`,
  `secondaryPeakMu`, `one_le_of_isHomoclinicOrbit_two_of_one_lt_abs`.
- Critical-zero curves $\gamma_b$ solving $f'(x_1) = x_2 = 0$ and $f'(x_1) = x_3 = 0$
  (Section III.A, lines 317–334): `criticalPoint`, `gammaBMagnitude`, `gammaBFirst`,
  `critical_zero_gammaBFirst`, `gammaBSecondX2`,
  `saddleFocusMap_criticalPoint_second_eq_zero_iff`.

## Formalization Notes

- **Sign of $(-1)^k \mu$ in the implicit second-iterate critical-zero system (lines 328–332 of
  `arXiv:2307.14518v1`)**: At the positive critical point
  $c_k = \exp\left(\frac{\pi(-k - 1/2) - \arctan(\omega / \rho)}{\omega}\right)$
  ($\rho, \omega > 0$, $\phi = 0$), one has
  $\cos(\omega \ln c_k) = \cos(-\pi/2 - \arctan(\omega/\rho) - k\pi) =
  -(-1)^k \frac{\omega}{\sqrt{\rho^2 + \omega^2}}$, so the first image is
  $f(c_k) = \mu - (-1)^k t_k$ (and by odd symmetry $f(-c_k) = -\mu + (-1)^k t_k$), where
  $t_k = \frac{\omega}{\sqrt{\rho^2 + \omega^2}}
  \exp\left(\frac{\rho}{\omega}(\pi(-k - 1/2) - \arctan(\omega/\rho))\right)$
  (`saddleFocusMap_criticalPoint`). Consequently $|x_2| = |\mu - (-1)^k t_k| =
  |(-1)^{k+1} \mu + t_k|$ (`gammaBSecondX2`,
  `abs_gammaBSecondX2_eq_abs_saddleFocusMap_criticalPoint`), and for $f(c_k) \neq 0$ the
  condition $x_3 = f(f(c_k)) = 0$ is equivalent to
  $0 = \mu + |(-1)^{k+1} \mu + t_k|^\rho \cos(\omega \ln |(-1)^{k+1} \mu + t_k|)$
  (`saddleFocusMap_criticalPoint_second_eq_zero_iff`). In lines 329–330, the intermediate
  expression is written as $x_2 = (-1)^k \mu + t_k$ (`paperGammaBSecondX2`), which flips
  the relative sign between $\mu$ and $t_k$: at $\rho = 1 > 0$, $\omega = 1 > 0$, $\phi = 0$, there
  exists $\mu < 0$ such that $c_0$ is a critical point whose second iterate vanishes
  ($f'(c_0) = 0$ and $f^{[2]}(c_0) = 0$), whereas
  $\mu + |(-1)^k \mu + t_k|^\rho \cos(\omega \ln |(-1)^k \mu + t_k|) < 0$ for every
  $k \in \mathbb{N}$ (`exists_critical_second_zero_not_paperGammaBSecond`).
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Function Set
open scoped Topology

/-! ### 1. Analytical organization of secondary homoclinic U-curves -/

section SecondaryHomoclinicCurves

/-- Explicit saddle-index function
$\rho(\mu) = 1 - \frac{\ln(-\cos(\omega \ln |\mu| + \phi))}{\ln |\mu|}$ parametrizing secondary
homoclinic U-curves on positive splitting domains $\mu > 0$. -/
noncomputable def secondaryHomoclinicRho (μ ω φ : ℝ) : ℝ :=
  1 - Real.log (-Real.cos (ω * Real.log |μ| + φ)) / Real.log |μ|

theorem secondaryHomoclinicRho_def :
    secondaryHomoclinicRho =
      fun μ ω φ ↦ 1 - Real.log (-Real.cos (ω * Real.log |μ| + φ)) / Real.log |μ| :=
  rfl

@[simp, grind =]
theorem secondaryHomoclinicRho_apply (μ ω φ : ℝ) :
    secondaryHomoclinicRho μ ω φ =
      1 - Real.log (-Real.cos (ω * Real.log |μ| + φ)) / Real.log |μ| :=
  rfl

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, abs_of_pos hx]

/-- For $0 < |\mu| < 1$ and $\rho > 1$, the first iterate $f(\mu)$ is strictly nonzero. -/
theorem saddleFocusMap_mu_ne_zero_of_one_lt_rho {μ ρ ω φ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : |μ| < 1)
    (hρ : 1 < ρ) : saddleFocusMap μ ρ ω φ μ ≠ 0 := by
  intro hg0
  have hle : |μ| ≤ |μ| ^ ρ := by
    have h := abs_saddleFocusMap_sub_sign_mul_le (zero_lt_one.trans hρ) μ ω φ μ
    rwa [hg0, zero_sub, sign_mul_self_eq_abs, abs_neg, abs_abs] at h
  have hlt : |μ| ^ ρ < |μ| := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (abs_pos.mpr hμ0) hμ1 hρ
  exact not_lt_of_ge hle hlt

/-- In the small-splitting regime $0 < |\mu| < 1$, no secondary homoclinic bifurcations occur in the
contractive half-plane $\rho > 1$. -/
theorem not_isHomoclinicOrbit_two_of_one_lt_rho {μ ρ ω φ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : |μ| < 1)
    (hρ : 1 < ρ) : ¬ IsHomoclinicOrbit μ ρ ω φ 2 := by
  rw [isHomoclinicOrbit_two_iff]
  rintro ⟨_, hg0⟩
  exact saddleFocusMap_mu_ne_zero_of_one_lt_rho hμ0 hμ1 hρ hg0

/-- Every secondary homoclinic bifurcation with $|\mu| < 1$ lies in the Shilnikov-or-borderline
half-plane $\rho \le 1$. -/
theorem le_one_of_isHomoclinicOrbit_two_of_abs_lt_one {μ ρ ω φ : ℝ} (hμ1 : |μ| < 1)
    (h : IsHomoclinicOrbit μ ρ ω φ 2) : ρ ≤ 1 := by
  by_contra hlt
  exact not_isHomoclinicOrbit_two_of_one_lt_rho (isHomoclinicOrbit_two_iff.mp h).1 hμ1
    (not_le.mp hlt) h

private lemma isHomoclinicOrbit_two_iff_secondaryHomoclinicRho_of_pos_of_ne_one {μ ρ ω φ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) :
    IsHomoclinicOrbit μ ρ ω φ 2 ↔
      Real.cos (ω * Real.log μ + φ) < 0 ∧ ρ = secondaryHomoclinicRho μ ω φ := by
  have hlog_ne : Real.log μ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hμ0 hμ1
  rw [isHomoclinicOrbit_two_iff, saddleFocusMap_of_pos hμ0, oneSidedSaddleFocusMap_apply]
  set θ := ω * Real.log μ + φ
  constructor
  · rintro ⟨_, hg0⟩
    have hprod : μ ^ ρ * (-Real.cos θ) = μ := by linarith
    have hrpow_pos : 0 < μ ^ ρ := Real.rpow_pos_of_pos hμ0 ρ
    have hneg_cos_pos : 0 < -Real.cos θ := by
      by_contra hle
      push Not at hle
      have hnp : μ ^ ρ * (-Real.cos θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrpow_pos.le hle
      linarith
    have hcos_neg : Real.cos θ < 0 := neg_pos.mp hneg_cos_pos
    have hrpow_eq : μ ^ (1 - ρ) = -Real.cos θ := by
      rw [Real.rpow_sub hμ0, Real.rpow_one, div_eq_iff hrpow_pos.ne']
      linarith
    have hlog_eq : (1 - ρ) * Real.log μ = Real.log (-Real.cos θ) := by
      rw [← Real.log_rpow hμ0, hrpow_eq]
    refine ⟨hcos_neg, ?_⟩
    rw [secondaryHomoclinicRho_apply, abs_of_pos hμ0]
    have hdiv : 1 - ρ = Real.log (-Real.cos θ) / Real.log μ :=
      (eq_div_iff hlog_ne).mpr hlog_eq
    linarith
  · rintro ⟨hcos_neg, rfl⟩
    refine ⟨hμ0.ne', ?_⟩
    have hneg_cos_pos : 0 < -Real.cos θ := neg_pos.mpr hcos_neg
    have hexp_arg :
        Real.log μ * secondaryHomoclinicRho μ ω φ =
          Real.log μ - Real.log (-Real.cos θ) := by
      rw [secondaryHomoclinicRho_apply, abs_of_pos hμ0, mul_sub, mul_one,
        mul_div_cancel₀ _ hlog_ne]
    have hrpow_val : μ ^ secondaryHomoclinicRho μ ω φ = μ / (-Real.cos θ) := by
      rw [Real.rpow_def_of_pos hμ0, hexp_arg, Real.exp_sub, Real.exp_log hμ0,
        Real.exp_log hneg_cos_pos]
    rw [hrpow_val]
    have hcos_ne : Real.cos θ ≠ 0 := hcos_neg.ne
    field_simp [hcos_ne]
    ring

/-- For $0 < \mu < 1$, secondary homoclinic orbits are given explicitly by the U-curve branches
$\rho = \mathrm{secondaryHomoclinicRho}(\mu, \omega, \phi)$ on the oscillatory intervals where
$\cos(\omega \ln \mu + \phi) < 0$. -/
theorem isHomoclinicOrbit_two_iff_secondaryHomoclinicRho {μ ρ ω φ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    IsHomoclinicOrbit μ ρ ω φ 2 ↔
      Real.cos (ω * Real.log μ + φ) < 0 ∧ ρ = secondaryHomoclinicRho μ ω φ :=
  isHomoclinicOrbit_two_iff_secondaryHomoclinicRho_of_pos_of_ne_one hμ0 hμ1.ne

/-- On every small-splitting U-curve domain ($0 < \mu < 1$, $\cos(\omega \ln \mu + \phi) < 0$),
`secondaryHomoclinicRho` is bounded above by $1$. -/
theorem secondaryHomoclinicRho_le_one {μ ω φ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcos : Real.cos (ω * Real.log μ + φ) < 0) :
    secondaryHomoclinicRho μ ω φ ≤ 1 := by
  rw [secondaryHomoclinicRho_apply, abs_of_pos hμ0]
  have hlog_mu : Real.log μ < 0 := Real.log_neg hμ0 hμ1
  have hneg_cos_le : -Real.cos (ω * Real.log μ + φ) ≤ 1 := by
    linarith [Real.neg_one_le_cos (ω * Real.log μ + φ)]
  have hlog_cos : Real.log (-Real.cos (ω * Real.log μ + φ)) ≤ 0 :=
    Real.log_nonpos (neg_pos.mpr hcos).le hneg_cos_le
  have hdiv : 0 ≤ Real.log (-Real.cos (ω * Real.log μ + φ)) / Real.log μ :=
    div_nonneg_of_nonpos hlog_cos hlog_mu.le
  linarith

/-- For $0 < \mu < 1$ and $\cos(\omega \ln \mu + \phi) < 0$, the secondary homoclinic U-curve
attains its peak $\rho = 1$ precisely when $\cos(\omega \ln \mu + \phi) = -1$. -/
theorem secondaryHomoclinicRho_eq_one_iff {μ ω φ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcos : Real.cos (ω * Real.log μ + φ) < 0) :
    secondaryHomoclinicRho μ ω φ = 1 ↔ Real.cos (ω * Real.log μ + φ) = -1 := by
  rw [secondaryHomoclinicRho_apply, abs_of_pos hμ0]
  have hlog_ne : Real.log μ ≠ 0 := (Real.log_neg hμ0 hμ1).ne
  have hpos : 0 < -Real.cos (ω * Real.log μ + φ) := neg_pos.mpr hcos
  constructor
  · intro heq
    have hdiv : Real.log (-Real.cos (ω * Real.log μ + φ)) / Real.log μ = 0 := by linarith
    have hlog0 : Real.log (-Real.cos (ω * Real.log μ + φ)) = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right hlog_ne
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · linarith
    · linarith
    · linarith
  · intro hcos_eq
    simp [hcos_eq]

/-- Along the Belyakov borderline $\rho = 1$ with $\mu > 0$, secondary homoclinic orbits occur
precisely where $\cos(\omega \ln \mu + \phi) = -1$. -/
theorem isHomoclinicOrbit_two_one_iff_cos_eq_neg_one {μ ω φ : ℝ} (hμ0 : 0 < μ) :
    IsHomoclinicOrbit μ 1 ω φ 2 ↔ Real.cos (ω * Real.log μ + φ) = -1 := by
  rw [isHomoclinicOrbit_two_iff, saddleFocusMap_of_pos hμ0, oneSidedSaddleFocusMap_apply,
    Real.rpow_one]
  constructor
  · rintro ⟨_, hg0⟩
    have hfac : μ * (1 + Real.cos (ω * Real.log μ + φ)) = 0 := by linarith
    have h1 : 1 + Real.cos (ω * Real.log μ + φ) = 0 := (mul_eq_zero.mp hfac).resolve_left hμ0.ne'
    linarith
  · intro hcos
    exact ⟨hμ0.ne', by rw [hcos]; ring⟩

/-- Positive splitting values $\mu_k = \exp\left(\frac{(-2k - 1)\pi - \phi}{\omega}\right)$ at
which the secondary homoclinic U-curves reach their $\rho = 1$ peaks. -/
noncomputable def secondaryPeakMu (ω φ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (((-2 * (k : ℝ) - 1) * Real.pi - φ) / ω)

theorem secondaryPeakMu_def :
    secondaryPeakMu = fun ω φ (k : ℕ) ↦ Real.exp (((-2 * (k : ℝ) - 1) * Real.pi - φ) / ω) :=
  rfl

@[simp, grind =]
theorem secondaryPeakMu_apply (ω φ : ℝ) (k : ℕ) :
    secondaryPeakMu ω φ k = Real.exp (((-2 * (k : ℝ) - 1) * Real.pi - φ) / ω) :=
  rfl

/-- Every peak parameter `secondaryPeakMu ω φ k` is strictly positive. -/
theorem secondaryPeakMu_pos (ω φ : ℝ) (k : ℕ) : 0 < secondaryPeakMu ω φ k :=
  Real.exp_pos _

/-- For $\omega > 0$, the secondary U-curve peak locations decrease strictly with $k$. -/
theorem strictAnti_secondaryPeakMu {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    StrictAnti (secondaryPeakMu ω φ) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  rw [secondaryPeakMu_apply, secondaryPeakMu_apply, Real.exp_lt_exp]
  refine div_lt_div_of_pos_right ?_ hω
  nlinarith [Real.pi_pos]

/-- For $\omega > 0$, the secondary homoclinic U-curve peaks accumulate at the primary homoclinic
value $\mu = 0$ as $k \to \infty$. -/
theorem tendsto_secondaryPeakMu_atTop {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    Tendsto (secondaryPeakMu ω φ) atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ ↦ (-2 * Real.pi / ω) * (k : ℝ) + (-Real.pi - φ) / ω)
      atTop atBot := by
    refine Tendsto.atBot_add ?_ tendsto_const_nhds
    exact Tendsto.const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω) tendsto_natCast_atTop_atTop
  refine (Real.tendsto_exp_atBot.comp hlin).congr fun k ↦ ?_
  simp only [Function.comp_apply, secondaryPeakMu_apply]
  congr 1
  ring

/-- For $\omega > 0$, all sufficiently large indices $k$ satisfy $\mu_k \in (0, 1)$. -/
theorem eventually_secondaryPeakMu_mem_Ioo {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∀ᶠ k : ℕ in atTop, secondaryPeakMu ω φ k ∈ Set.Ioo 0 1 := by
  filter_upwards [(tendsto_secondaryPeakMu_atTop hω φ).eventually (gt_mem_nhds zero_lt_one)]
    with k hk
  exact ⟨secondaryPeakMu_pos ω φ k, hk⟩

/-- For $\omega > 0$, every peak parameter `secondaryPeakMu ω φ k` yields a secondary homoclinic
orbit on the borderline $\rho = 1$. -/
theorem isHomoclinicOrbit_two_secondaryPeakMu {ω : ℝ} (hω : 0 < ω) (φ : ℝ) (k : ℕ) :
    IsHomoclinicOrbit (secondaryPeakMu ω φ k) 1 ω φ 2 := by
  rw [isHomoclinicOrbit_two_one_iff_cos_eq_neg_one (secondaryPeakMu_pos ω φ k),
    secondaryPeakMu_apply, Real.log_exp, mul_div_cancel₀ _ hω.ne']
  have harg : ((-2 * (k : ℝ) - 1) * Real.pi - φ) + φ = -Real.pi - k * (2 * Real.pi) := by ring
  rw [harg, Real.cos_sub_nat_mul_two_pi, Real.cos_neg, Real.cos_pi]

/-- Orientation reversal for large splitting ($|\mu| > 1$): no secondary homoclinic bifurcations
occur in the Shilnikov half-plane $\rho < 1$. -/
theorem not_isHomoclinicOrbit_two_of_lt_one_of_one_lt_abs {μ ρ ω φ : ℝ} (hμ1 : 1 < |μ|)
    (hρ : ρ < 1) : ¬ IsHomoclinicOrbit μ ρ ω φ 2 := by
  rw [isHomoclinicOrbit_two_iff]
  rintro ⟨hμ0, hg0⟩
  have hprod : μ + |μ| ^ ρ * Real.cos (ω * Real.log |μ| + φ) = 0 := by
    rw [saddleFocusMap_apply] at hg0
    exact (mul_eq_zero.mp hg0).resolve_left (mt Real.sign_eq_zero_iff.mp hμ0)
  have hle : |μ| ≤ |μ| ^ ρ := by
    have heq : -μ = |μ| ^ ρ * Real.cos (ω * Real.log |μ| + φ) := by linarith
    calc |μ| = |-μ| := (abs_neg μ).symm
      _ = |(|μ| ^ ρ * Real.cos (ω * Real.log |μ| + φ))| := by rw [heq]
      _ = |μ| ^ ρ * |Real.cos (ω * Real.log |μ| + φ)| := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg μ) ρ)]
      _ ≤ |μ| ^ ρ := mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg μ) ρ)
          (Real.abs_cos_le_one _)
  have hlt : |μ| ^ ρ < |μ| := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hμ1 hρ
  exact not_lt_of_ge hle hlt

/-- Every secondary homoclinic bifurcation with $|\mu| > 1$ satisfies $\rho \ge 1$. -/
theorem one_le_of_isHomoclinicOrbit_two_of_one_lt_abs {μ ρ ω φ : ℝ} (hμ1 : 1 < |μ|)
    (h : IsHomoclinicOrbit μ ρ ω φ 2) : 1 ≤ ρ := by
  by_contra hlt
  exact not_isHomoclinicOrbit_two_of_lt_one_of_one_lt_abs hμ1 (not_le.mp hlt) h

/-- For $\mu > 1$, secondary homoclinic U-curves are parametrized by the same formula
`secondaryHomoclinicRho` on oscillatory intervals where $\cos(\omega \ln \mu + \phi) < 0$. -/
theorem isHomoclinicOrbit_two_iff_secondaryHomoclinicRho_of_one_lt {μ ρ ω φ : ℝ} (hμ1 : 1 < μ) :
    IsHomoclinicOrbit μ ρ ω φ 2 ↔
      Real.cos (ω * Real.log μ + φ) < 0 ∧ ρ = secondaryHomoclinicRho μ ω φ :=
  isHomoclinicOrbit_two_iff_secondaryHomoclinicRho_of_pos_of_ne_one
    (zero_lt_one.trans hμ1) hμ1.ne'

/-- On every large-splitting U-curve domain ($\mu > 1$, $\cos(\omega \ln \mu + \phi) < 0$),
`secondaryHomoclinicRho` lies in $[1, \infty)$. -/
theorem one_le_secondaryHomoclinicRho {μ ω φ : ℝ} (hμ1 : 1 < μ)
    (hcos : Real.cos (ω * Real.log μ + φ) < 0) :
    1 ≤ secondaryHomoclinicRho μ ω φ := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ1
  rw [secondaryHomoclinicRho_apply, abs_of_pos hμ0]
  have hlog_mu : 0 < Real.log μ := Real.log_pos hμ1
  have hneg_cos_le : -Real.cos (ω * Real.log μ + φ) ≤ 1 := by
    linarith [Real.neg_one_le_cos (ω * Real.log μ + φ)]
  have hlog_cos : Real.log (-Real.cos (ω * Real.log μ + φ)) ≤ 0 :=
    Real.log_nonpos (neg_pos.mpr hcos).le hneg_cos_le
  have hdiv : Real.log (-Real.cos (ω * Real.log μ + φ)) / Real.log μ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog_cos hlog_mu.le
  linarith

end SecondaryHomoclinicCurves

/-! ### 2. Critical-zero curves $\gamma_b$ and second-iterate sign analysis -/

section CriticalZeroCurves

/-- Positive critical points
$c_k(\rho, \omega) = \exp\left(\frac{\pi(-k - 1/2) - \arctan(\omega / \rho)}{\omega}\right)$ of
`saddleFocusMap μ ρ ω 0`. -/
noncomputable def criticalPoint (ρ ω : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ)) / ω)

theorem criticalPoint_def :
    criticalPoint = fun ρ ω (k : ℕ) ↦
      Real.exp ((Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ)) / ω) :=
  rfl

@[simp, grind =]
theorem criticalPoint_apply (ρ ω : ℝ) (k : ℕ) :
    criticalPoint ρ ω k =
      Real.exp ((Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ)) / ω) :=
  rfl

/-- Every critical point `criticalPoint ρ ω k` is strictly positive. -/
theorem criticalPoint_pos (ρ ω : ℝ) (k : ℕ) : 0 < criticalPoint ρ ω k :=
  Real.exp_pos _

private lemma cos_add_nat_mul_pi (θ : ℝ) (k : ℕ) :
    Real.cos (θ + k * Real.pi) = (-1 : ℝ) ^ k * Real.cos θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : θ + ((k + 1 : ℕ) : ℝ) * Real.pi = (θ + k * Real.pi) + Real.pi := by
      push_cast
      ring
    rw [hstep, Real.cos_add_pi, ih, pow_succ']
    ring

/-- For $\rho > 0$ and $\omega > 0$, `criticalPoint ρ ω k` is a critical point of
`saddleFocusMap μ ρ ω 0`. -/
theorem deriv_saddleFocusMap_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (μ : ℝ) (k : ℕ) :
    deriv (saddleFocusMap μ ρ ω 0) (criticalPoint ρ ω k) = 0 := by
  have hc_pos : 0 < criticalPoint ρ ω k := criticalPoint_pos ρ ω k
  rw [deriv_saddleFocusMap hρ hc_pos.ne', abs_of_pos hc_pos, criticalPoint_apply, Real.log_exp,
    mul_div_cancel₀ _ hω.ne']
  have harg : Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ) + 0 + Real.arctan (ω / ρ) =
      -(Real.pi / 2 + k * Real.pi) := by ring
  rw [harg, Real.cos_neg, cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- By even symmetry of the derivative, `-criticalPoint ρ ω k` is also a critical point of
`saddleFocusMap μ ρ ω 0` for $\rho > 0$ and $\omega > 0$. -/
theorem deriv_saddleFocusMap_neg_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (μ : ℝ)
    (k : ℕ) : deriv (saddleFocusMap μ ρ ω 0) (-criticalPoint ρ ω k) = 0 := by
  have hc_pos : 0 < criticalPoint ρ ω k := criticalPoint_pos ρ ω k
  have hneg_ne : -criticalPoint ρ ω k ≠ 0 := neg_ne_zero.mpr hc_pos.ne'
  rw [deriv_saddleFocusMap hρ hneg_ne, abs_neg, ← deriv_saddleFocusMap hρ hc_pos.ne']
  exact deriv_saddleFocusMap_criticalPoint hρ hω μ k

/-- Positive critical-value offset amplitude
$\frac{\omega}{\sqrt{\rho^2 + \omega^2}} \exp\left(\frac{\rho}{\omega}\left(\pi(-k - 1/2) -
\arctan\frac{\omega}{\rho}\right)\right)$ along $\gamma_b$. -/
noncomputable def gammaBMagnitude (ρ ω : ℝ) (k : ℕ) : ℝ :=
  (ω / √(ρ ^ 2 + ω ^ 2)) *
    Real.exp ((ρ / ω) * (Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ)))

theorem gammaBMagnitude_def :
    gammaBMagnitude = fun ρ ω (k : ℕ) ↦
      (ω / √(ρ ^ 2 + ω ^ 2)) *
        Real.exp ((ρ / ω) * (Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ))) :=
  rfl

@[simp, grind =]
theorem gammaBMagnitude_apply (ρ ω : ℝ) (k : ℕ) :
    gammaBMagnitude ρ ω k =
      (ω / √(ρ ^ 2 + ω ^ 2)) *
        Real.exp ((ρ / ω) * (Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ))) :=
  rfl

/-- For $\omega > 0$, `gammaBMagnitude ρ ω k` is strictly positive. -/
theorem gammaBMagnitude_pos {ρ ω : ℝ} (hω : 0 < ω) (k : ℕ) : 0 < gammaBMagnitude ρ ω k := by
  rw [gammaBMagnitude_apply]
  have hsq : 0 < ρ ^ 2 + ω ^ 2 := by positivity
  positivity

/-- First-iterate critical-zero parameter curve
$\mu_k(\rho, \omega) = (-1)^k \cdot \mathrm{gammaBMagnitude}(\rho, \omega, k)$ solving
$f'(c_k) = f(c_k) = 0$. -/
noncomputable def gammaBFirst (ρ ω : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k

theorem gammaBFirst_def :
    gammaBFirst = fun ρ ω k ↦ (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k :=
  rfl

@[simp, grind =]
theorem gammaBFirst_apply (ρ ω : ℝ) (k : ℕ) :
    gammaBFirst ρ ω k = (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k :=
  rfl

/-- For $\omega > 0$ and even $k$, `gammaBFirst ρ ω k` lies in the upper half-plane $\mu > 0$. -/
theorem gammaBFirst_pos_of_even {ρ ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : Even k) :
    0 < gammaBFirst ρ ω k := by
  rw [gammaBFirst_apply, hk.neg_one_pow, one_mul]
  exact gammaBMagnitude_pos hω k

/-- For $\omega > 0$ and odd $k$, `gammaBFirst ρ ω k` lies in the lower half-plane $\mu < 0$. -/
theorem gammaBFirst_neg_of_odd {ρ ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : Odd k) :
    gammaBFirst ρ ω k < 0 := by
  rw [gammaBFirst_apply, hk.neg_one_pow, neg_one_mul, neg_lt_zero]
  exact gammaBMagnitude_pos hω k

/-- Exact image of `criticalPoint ρ ω k` under `saddleFocusMap μ ρ ω 0` for $\rho > 0$ and
$\omega > 0$. -/
theorem saddleFocusMap_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (μ : ℝ) (k : ℕ) :
    saddleFocusMap μ ρ ω 0 (criticalPoint ρ ω k) = μ - (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k := by
  have hc_pos : 0 < criticalPoint ρ ω k := criticalPoint_pos ρ ω k
  rw [saddleFocusMap_of_pos hc_pos, oneSidedSaddleFocusMap_apply, add_zero]
  have hrpow : (criticalPoint ρ ω k) ^ ρ =
      Real.exp ((ρ / ω) * (Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ))) := by
    rw [Real.rpow_def_of_pos hc_pos, criticalPoint_apply, Real.log_exp]
    congr 1
    ring
  have hcos : Real.cos (ω * Real.log (criticalPoint ρ ω k)) =
      -((-1 : ℝ) ^ k * (ω / √(ρ ^ 2 + ω ^ 2))) := by
    rw [criticalPoint_apply, Real.log_exp, mul_div_cancel₀ _ hω.ne']
    have harg : Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (ω / ρ) =
        -((Real.pi / 2 + Real.arctan (ω / ρ)) + k * Real.pi) := by ring
    have hrad_pos : 0 < 1 + (ω / ρ) ^ 2 := by positivity
    have hsqrt_ne : √(1 + (ω / ρ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have hdecomp : √(ρ ^ 2 + ω ^ 2) = ρ * √(1 + (ω / ρ) ^ 2) := by
      have hsq : ρ ^ 2 + ω ^ 2 = ρ ^ 2 * (1 + (ω / ρ) ^ 2) := by field_simp [hρ.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    have hsin : Real.sin (Real.arctan (ω / ρ)) = ω / √(ρ ^ 2 + ω ^ 2) := by
      rw [Real.sin_arctan, hdecomp]
      field_simp [hρ.ne', hsqrt_ne]
    have hcos_shift : Real.cos (Real.pi / 2 + Real.arctan (ω / ρ)) =
        -Real.sin (Real.arctan (ω / ρ)) := by
      rw [add_comm, Real.cos_add_pi_div_two]
    rw [harg, Real.cos_neg, cos_add_nat_mul_pi, hcos_shift, hsin]
    ring
  rw [hrpow, hcos, gammaBMagnitude_apply]
  ring

/-- Exact image of `-criticalPoint ρ ω k` under `saddleFocusMap μ ρ ω 0` for $\rho > 0$ and
$\omega > 0$. -/
theorem saddleFocusMap_neg_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (μ : ℝ) (k : ℕ) :
    saddleFocusMap μ ρ ω 0 (-criticalPoint ρ ω k) =
      -μ + (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k := by
  rw [saddleFocusMap_neg, saddleFocusMap_criticalPoint hρ hω μ k]
  ring

/-- Evaluating `saddleFocusMap` at $\mu = \mathrm{gammaBFirst}(\rho, \omega, k)$ sends
`criticalPoint ρ ω k` to $0$. -/
theorem saddleFocusMap_gammaBFirst_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (k : ℕ) :
    saddleFocusMap (gammaBFirst ρ ω k) ρ ω 0 (criticalPoint ρ ω k) = 0 := by
  rw [saddleFocusMap_criticalPoint hρ hω, gammaBFirst_apply, sub_self]

/-- Along $\mu = \mathrm{gammaBFirst}(\rho, \omega, k)$ ($\rho > 0$, $\omega > 0$),
`criticalPoint ρ ω k` is simultaneously a critical point and a zero of the first iterate of
`saddleFocusMap`. -/
theorem critical_zero_gammaBFirst {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω) (k : ℕ) :
    saddleFocusMap (gammaBFirst ρ ω k) ρ ω 0 (criticalPoint ρ ω k) = 0 ∧
      deriv (saddleFocusMap (gammaBFirst ρ ω k) ρ ω 0) (criticalPoint ρ ω k) = 0 :=
  ⟨saddleFocusMap_gammaBFirst_criticalPoint hρ hω k,
    deriv_saddleFocusMap_criticalPoint hρ hω (gammaBFirst ρ ω k) k⟩

/-- Repaired intermediate critical-value expression
$x_2 = (-1)^{k+1} \mu + \mathrm{gammaBMagnitude}(\rho, \omega, k)$ whose magnitude matches
$|f(c_k)| = |f(-c_k)|$. -/
noncomputable def gammaBSecondX2 (μ ρ ω : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * μ + gammaBMagnitude ρ ω k

theorem gammaBSecondX2_def :
    gammaBSecondX2 = fun μ ρ ω k ↦ (-1 : ℝ) ^ (k + 1) * μ + gammaBMagnitude ρ ω k :=
  rfl

@[simp, grind =]
theorem gammaBSecondX2_apply (μ ρ ω : ℝ) (k : ℕ) :
    gammaBSecondX2 μ ρ ω k = (-1 : ℝ) ^ (k + 1) * μ + gammaBMagnitude ρ ω k :=
  rfl

/-- For $\rho > 0$ and $\omega > 0$, `|gammaBSecondX2 μ ρ ω k|` equals the magnitude of the first
image of `criticalPoint ρ ω k`. -/
theorem abs_gammaBSecondX2_eq_abs_saddleFocusMap_criticalPoint {ρ ω : ℝ} (hρ : 0 < ρ)
    (hω : 0 < ω) (μ : ℝ) (k : ℕ) :
    |gammaBSecondX2 μ ρ ω k| = |saddleFocusMap μ ρ ω 0 (criticalPoint ρ ω k)| := by
  rw [saddleFocusMap_criticalPoint hρ hω μ k, gammaBSecondX2_apply]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hrel : (-1 : ℝ) ^ (k + 1) * μ + gammaBMagnitude ρ ω k =
      -((-1 : ℝ) ^ k) * (μ - (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k) := by
    calc (-1 : ℝ) ^ (k + 1) * μ + gammaBMagnitude ρ ω k
        = -((-1 : ℝ) ^ k) * μ + ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * gammaBMagnitude ρ ω k := by
            rw [pow_succ', hsq]; ring
      _ = -((-1 : ℝ) ^ k) * (μ - (-1 : ℝ) ^ k * gammaBMagnitude ρ ω k) := by ring
  rw [hrel, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Repaired second-iterate critical-zero characterization: for $\rho > 0$, $\omega > 0$, and
$f(c_k) \neq 0$, the second iterate $f(f(c_k))$ vanishes if and only if
$0 = \mu + |\mathrm{gammaBSecondX2}(\mu, \rho, \omega, k)|^\rho
\cos(\omega \ln |\mathrm{gammaBSecondX2}(\mu, \rho, \omega, k)|)$. -/
theorem saddleFocusMap_criticalPoint_second_eq_zero_iff {μ ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω)
    {k : ℕ} (hx2 : saddleFocusMap μ ρ ω 0 (criticalPoint ρ ω k) ≠ 0) :
    saddleFocusMap μ ρ ω 0 (saddleFocusMap μ ρ ω 0 (criticalPoint ρ ω k)) = 0 ↔
      0 = μ + |gammaBSecondX2 μ ρ ω k| ^ ρ *
        Real.cos (ω * Real.log |gammaBSecondX2 μ ρ ω k|) := by
  set x2 := saddleFocusMap μ ρ ω 0 (criticalPoint ρ ω k)
  have hs_ne : Real.sign x2 ≠ 0 := mt Real.sign_eq_zero_iff.mp hx2
  rw [saddleFocusMap_apply, add_zero, mul_eq_zero, or_iff_right hs_ne,
    abs_gammaBSecondX2_eq_abs_saddleFocusMap_criticalPoint hρ hω μ k, eq_comm]

/-- Intermediate expression $(-1)^k \mu + \mathrm{gammaBMagnitude}(\rho, \omega, k)$ displayed in
the paper's second-iterate critical-zero system. -/
noncomputable def paperGammaBSecondX2 (μ ρ ω : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * μ + gammaBMagnitude ρ ω k

theorem paperGammaBSecondX2_def :
    paperGammaBSecondX2 = fun μ ρ ω k ↦ (-1 : ℝ) ^ k * μ + gammaBMagnitude ρ ω k :=
  rfl

@[simp, grind =]
theorem paperGammaBSecondX2_apply (μ ρ ω : ℝ) (k : ℕ) :
    paperGammaBSecondX2 μ ρ ω k = (-1 : ℝ) ^ k * μ + gammaBMagnitude ρ ω k :=
  rfl

private lemma strictMonoOn_mul_cos_log :
    StrictMonoOn (fun y : ℝ ↦ y * Real.cos (Real.log y)) (Ioo (Real.exp (-Real.pi / 2)) 1) := by
  set e2 := Real.exp (-Real.pi / 2)
  have he2_pos : 0 < e2 := Real.exp_pos _
  set ψ : ℝ → ℝ := fun y ↦ y * Real.cos (Real.log y)
  have hψ_deriv : ∀ y > 0, HasDerivAt ψ (Real.cos (Real.log y) - Real.sin (Real.log y)) y := by
    intro y hy
    have hd := (hasDerivAt_id y).mul ((Real.hasDerivAt_log hy.ne').cos)
    refine hd.congr_deriv ?_
    dsimp only [id]
    field_simp [hy.ne']
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo e2 1) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact (hψ_deriv y (he2_pos.trans hy.1)).continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hy
    have hy_pos : 0 < y := he2_pos.trans hy.1
    rw [(hψ_deriv y hy_pos).deriv]
    have hlog_gt : -Real.pi / 2 < Real.log y := by
      have h := Real.log_lt_log he2_pos hy.1
      rwa [show Real.log e2 = -Real.pi / 2 by dsimp only [e2]; rw [Real.log_exp]] at h
    have hlog_lt : Real.log y < 0 := Real.log_neg hy_pos hy.2
    have hcos_pos : 0 < Real.cos (Real.log y) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hlog_lt.trans (by linarith [Real.pi_pos])⟩
    have hsin_neg : Real.sin (Real.log y) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hlog_lt (by linarith [Real.pi_pos])
    linarith

private lemma abs_paperGammaBSecondX2_lt {μ : ℝ} (hμ : μ < 0) (k : ℕ) :
    |paperGammaBSecondX2 μ 1 1 k| < gammaBMagnitude 1 1 0 - μ := by
  set t0 := gammaBMagnitude 1 1 0
  have ht0_pos : 0 < t0 := gammaBMagnitude_pos zero_lt_one 0
  have hu_abs : t0 - μ = |μ| + t0 := by
    rw [abs_of_neg hμ]
    ring
  rw [hu_abs, paperGammaBSecondX2_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, one_mul]
    rw [abs_lt, abs_of_neg hμ]
    constructor <;> linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have htk_lt : gammaBMagnitude 1 1 k < t0 := by
      have hexp_lt :
          Real.exp ((1 / 1 : ℝ) * (Real.pi * (-(k : ℝ) - 1 / 2) - Real.arctan (1 / 1))) <
            Real.exp ((1 / 1 : ℝ) * (Real.pi * (-(0 : ℕ) - 1 / 2) - Real.arctan (1 / 1))) := by
        rw [Real.exp_lt_exp]
        nlinarith [Real.pi_pos]
      dsimp only [t0]
      rw [gammaBMagnitude_apply, gammaBMagnitude_apply]
      exact mul_lt_mul_of_pos_left hexp_lt (by positivity)
    have htri := abs_add_le ((-1 : ℝ) ^ k * μ) (gammaBMagnitude 1 1 k)
    have habs_m : |(-1 : ℝ) ^ k * μ| = |μ| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have habs_t : |gammaBMagnitude 1 1 k| = gammaBMagnitude 1 1 k :=
      abs_of_pos (gammaBMagnitude_pos zero_lt_one k)
    linarith

/-- At $\rho = 1 > 0$, $\omega = 1 > 0$, $\phi = 0$, there exists $\mu < 0$ such that
`criticalPoint 1 1 0` is a critical point whose second iterate under `saddleFocusMap μ 1 1 0`
equals $0$, while the displayed equation with `paperGammaBSecondX2` fails to hold for every
$k \in \mathbb{N}$. -/
theorem exists_critical_second_zero_not_paperGammaBSecond :
    ∃ μ ∈ Set.Ioo (gammaBMagnitude 1 1 0 - 1) (gammaBMagnitude 1 1 0 - Real.exp (-Real.pi / 4)),
      μ < 0 ∧
      deriv (saddleFocusMap μ 1 1 0) (criticalPoint 1 1 0) = 0 ∧
      (saddleFocusMap μ 1 1 0)^[2] (criticalPoint 1 1 0) = 0 ∧
      ∀ k : ℕ, μ + |paperGammaBSecondX2 μ 1 1 k| ^ (1 : ℝ) *
        Real.cos (1 * Real.log |paperGammaBSecondX2 μ 1 1 k|) ≠ 0 := by
  set t0 := gammaBMagnitude 1 1 0
  set e1 := Real.exp (-Real.pi / 4)
  set e2 := Real.exp (-Real.pi / 2)
  have ht0_pos : 0 < t0 := gammaBMagnitude_pos zero_lt_one 0
  have he1_pos : 0 < e1 := Real.exp_pos _
  have hpi_gt_three : 3 < Real.pi := by
    have hlt : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by positivity)
    rw [Real.sin_pi_div_six] at hlt
    linarith
  have hpi4_exp : 7 / 4 < Real.exp (Real.pi / 4) := by
    linarith [Real.add_one_le_exp (Real.pi / 4)]
  have he1_lt : e1 < 4 / 7 := by
    have hneg : -Real.pi / 4 = -(Real.pi / 4) := by ring
    rw [show e1 = Real.exp (-Real.pi / 4) from rfl, hneg, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  have he2_eq_sq : e2 = e1 * e1 := by
    dsimp only [e1, e2]
    rw [← Real.exp_add]
    congr 1
    ring
  have he2_lt_third : e2 < 1 / 3 := by rw [he2_eq_sq]; nlinarith
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_sqrt2_lt : 1 / √2 < 5 / 7 := by
    rw [div_lt_div_iff₀ hsqrt2_pos (by norm_num)]
    have hgt : 7 / 5 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have ht0_val : t0 = (1 / √2) * (e1 * e2) := by
    dsimp only [t0, e1, e2]
    rw [gammaBMagnitude_apply, div_one, one_mul, Real.arctan_one, ← Real.exp_add,
      show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]
    congr 2
    ring
  set a := t0 - 1
  set b := t0 - e1
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb_lt_neg_e2 : b < -e2 := by
    have hsum_lt : (1 / √2) * e2 + e1 < 1 := by nlinarith
    have hfac : b + e2 = e1 * ((1 / √2) * e2 + e1 - 1) := by
      dsimp only [b]; rw [ht0_val, he2_eq_sq]; ring
    linarith [mul_neg_of_pos_of_neg he1_pos (sub_neg.mpr hsum_lt)]
  set F : ℝ → ℝ := fun μ ↦ μ + (t0 - μ) * Real.cos (Real.log (t0 - μ))
  have hcont : ContinuousOn F (Icc a b) := by
    intro μ hμ
    have hu_pos : 0 < t0 - μ := by
      have hμ_le : μ ≤ b := hμ.2
      dsimp only [b] at hμ_le
      linarith
    have hsub : ContinuousAt (fun y : ℝ ↦ t0 - y) μ := continuousAt_const.sub continuousAt_id
    have hlog : ContinuousAt (fun y : ℝ ↦ Real.log (t0 - y)) μ :=
      (Real.continuousAt_log hu_pos.ne').comp hsub
    exact (continuousAt_id.add (hsub.mul (Real.continuous_cos.continuousAt.comp hlog)))
      |>.continuousWithinAt
  have hFa : 0 < F a := by
    dsimp only [F, a]
    rw [show t0 - (t0 - 1) = 1 by ring, Real.log_one, Real.cos_zero]
    linarith
  have hFb : F b < 0 := by
    have hlog_e1 : Real.log e1 = -(Real.pi / 4) := by dsimp only [e1]; rw [Real.log_exp]; ring
    have hinv_eq_div : 1 / √2 = √2 / 2 := by
      rw [div_eq_div_iff hsqrt2_pos.ne' (by norm_num)]
      calc 1 * 2 = 2 := by ring
        _ = √2 * √2 := (Real.mul_self_sqrt (by norm_num)).symm
    dsimp only [F, b]
    rw [show t0 - (t0 - e1) = e1 by ring, hlog_e1, Real.cos_neg, Real.cos_pi_div_four,
      ht0_val, hinv_eq_div]
    have hprod_lt : (√2 / 2) * (1 + e2) < 1 := by nlinarith
    have hrew : (√2 / 2) * (e1 * e2) - e1 + e1 * (√2 / 2) =
        e1 * ((√2 / 2) * (1 + e2) - 1) := by ring
    rw [hrew]
    nlinarith
  obtain ⟨μ, hμ_Icc, hFμ⟩ :=
    intermediate_value_Icc' hab.le hcont (⟨hFb.le, hFa.le⟩ : (0 : ℝ) ∈ Icc (F b) (F a))
  have hμ_ne_a : μ ≠ a := by rintro rfl; exact hFa.ne' hFμ
  have hμ_ne_b : μ ≠ b := by rintro rfl; exact hFb.ne hFμ
  have hμ_Ioo : μ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hμ_Icc.1 hμ_ne_a.symm, lt_of_le_of_ne hμ_Icc.2 hμ_ne_b⟩
  have hμ_lt_neg_e2 : μ < -e2 := hμ_Ioo.2.trans hb_lt_neg_e2
  have hμ_neg : μ < 0 := by linarith [Real.exp_pos (-Real.pi / 2)]
  set u_true := t0 - μ
  have hu_true_gt : e1 < u_true := by dsimp only [u_true, b] at hμ_Ioo ⊢; linarith [hμ_Ioo.2]
  have hu_true_lt : u_true < 1 := by dsimp only [u_true, a] at hμ_Ioo ⊢; linarith [hμ_Ioo.1]
  have hx2_eq : saddleFocusMap μ 1 1 0 (criticalPoint 1 1 0) = -u_true := by
    rw [saddleFocusMap_criticalPoint zero_lt_one zero_lt_one μ 0]
    dsimp only [t0, u_true]
    ring
  have hiter2 : (saddleFocusMap μ 1 1 0)^[2] (criticalPoint 1 1 0) = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hx2_eq,
      saddleFocusMap_of_neg (neg_lt_zero.mpr (he1_pos.trans hu_true_gt)), neg_neg, Real.rpow_one,
      one_mul, add_zero]
    have hF_zero : μ + u_true * Real.cos (Real.log u_true) = 0 := hFμ
    linarith
  refine ⟨μ, hμ_Ioo, hμ_neg, deriv_saddleFocusMap_criticalPoint zero_lt_one zero_lt_one μ 0,
    hiter2, fun k ↦ ?_⟩
  set uk := |paperGammaBSecondX2 μ 1 1 k|
  have huk_lt : uk < u_true := abs_paperGammaBSecondX2_lt hμ_neg k
  rw [Real.rpow_one, one_mul]
  suffices hstrict : μ + uk * Real.cos (Real.log uk) < 0 from hstrict.ne
  rcases le_or_gt uk e2 with huk_le | huk_gt
  · have hcos_le : uk * Real.cos (Real.log uk) ≤ uk :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.cos_le_one _)
    linarith
  · have he2_lt_e1 : e2 < e1 := by rw [he2_eq_sq]; nlinarith
    have hu_true_mem : u_true ∈ Ioo e2 1 := ⟨he2_lt_e1.trans hu_true_gt, hu_true_lt⟩
    have huk_mem : uk ∈ Ioo e2 1 := ⟨huk_gt, huk_lt.trans hu_true_lt⟩
    have hlt_ψ : uk * Real.cos (Real.log uk) < u_true * Real.cos (Real.log u_true) :=
      strictMonoOn_mul_cos_log huk_mem hu_true_mem huk_lt
    have hF_zero : μ + u_true * Real.cos (Real.log u_true) = 0 := hFμ
    linarith

end CriticalZeroCurves

end Papers.arxiv_2307_14518
end
