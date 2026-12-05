module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic

import PaperLib.NumberTheory.ModularForms.AppellLerch.DenominatorIdentity

/-!
# Half-Integer Shift Specializations of $\Phi_1^{(-)[1/2, 1/2]}$ and
$\widehat{\mathrm{osp}}(3|2)$ Series

This module formalizes Minoru Wakimoto's Section 3 specialization formulas for the alternating
level-$1/2$ Appell–Lerch function $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b, z - a\tau - b, 0)$
with half-integer shift parameters $a = m / 2 \in \frac{1}{2}\mathbb{Z}_{\ge 0}$ and
$b = \ell / 2 \in \frac{1}{2}\mathbb{Z}$, together with the four closed-form series evaluations in
terms of Mumford's classical theta functions $\theta_{00}, \theta_{01}, \theta_{10}, \theta_{11}$.

## Main declarations

- `Papers.arxiv_2305_08618.summable_appellPhi1_neg_half_half_series`,
  `Papers.arxiv_2305_08618.hasSum_appellPhi1_neg_half_half_series`,
  `Papers.arxiv_2305_08618.appellPhi1_neg_half_half_series_eq`: unconditional series re-expression
  of
  $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ for $a = m / 2$ and
  $b = \ell / 2$.
- `Papers.arxiv_2305_08618.appellPhi1_add_sign_appellPhi2_neg_half_half_eq`: evaluation of
  $(\Phi_1^{(-)[1/2, 1/2]} + (-1)^m \Phi_2^{(-)[1/2, 1/2]})(\tau, z + a\tau + b, z - a\tau - b, 0)$
  under the parity condition $2 \mid (m + 1)\ell$ and $z + a\tau + b \notin \mathbb{Z}\tau +
  \mathbb{Z}$, vanishing when $m$ is even and reducing to a finite $q$-polynomial multiple of
  $\theta_{11}(\tau, z)$ when $m$ is odd.
- `Papers.arxiv_2305_08618.appellPhiStar_neg_half_half_odd_cond_ne_zero`: sharpness witness at
  $m = 2, \ell = 1, \tau = i, z = 1/3$ showing that the parity hypothesis $2 \mid (m + 1)\ell$
  cannot be omitted.
- `Papers.arxiv_2305_08618.appellPhi1_neg_half_half_odd_shift_eq`: explicit formula for
  $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ when $m$ is odd ($a \in
  \frac{1}{2}\mathbb{N}_{\mathrm{odd}}$) and $z, z + a\tau + b \notin \mathbb{Z}\tau +
  \mathbb{Z}$.
- `Papers.arxiv_2305_08618.summable_osp32_alt_half_shift`,
  `Papers.arxiv_2305_08618.summable_osp32_pos_half_shift`,
  `Papers.arxiv_2305_08618.summable_osp32_alt_int`,
  `Papers.arxiv_2305_08618.summable_osp32_pos_int`,
  `Papers.arxiv_2305_08618.tsum_osp32_alt_half_shift`,
  `Papers.arxiv_2305_08618.tsum_osp32_pos_half_shift`,
  `Papers.arxiv_2305_08618.tsum_osp32_alt_int`,
  `Papers.arxiv_2305_08618.tsum_osp32_pos_int`: summability and exact Mumford-theta evaluations of
  the
  four $n$-shifted alternating and non-alternating series on their natural punctured domains
  (extending across $z \in \mathbb{Z}\tau + \mathbb{Z}$ by continuity where regular).
- `Papers.arxiv_2305_08618.osp32_spec_I_nonvacuity`: concrete non-vacuity witness at $\tau = i$,
  instantiating all four evaluations at $z = 1/3$ and the half-shifted alternating identity at
  $z = 0$.

## Source correspondence

- Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{\mathrm{sl}}(2|1)$ and $\widehat{\mathrm{osp}}(3|2)$*,
  `main.tex` (`arXiv:2305.08618`), Section
  `\label{sec:Phi1(-)(1/2,1/2)}` (lines 824–1152):
  - `\eqref{App:eqn:2023-504b}`: `Papers.arxiv_2305_08618.appellPhi1_neg_half_half_series_eq`.
  - `\label{App:lemma:2023-503a}` (1):
    `Papers.arxiv_2305_08618.appellPhi1_add_sign_appellPhi2_neg_half_half_eq`.
  - `\label{App:lemma:2023-503a}` (2):
    `Papers.arxiv_2305_08618.appellPhi1_neg_half_half_odd_shift_eq`.
  - `\label{App:prop:2023-503a}` (`\eqref{App:eqn:2023-503c1}`–`\eqref{App:eqn:2023-503c4}`):
    `Papers.arxiv_2305_08618.tsum_osp32_alt_half_shift`,
  `Papers.arxiv_2305_08618.tsum_osp32_pos_half_shift`,
    `Papers.arxiv_2305_08618.tsum_osp32_alt_int`, `Papers.arxiv_2305_08618.tsum_osp32_pos_int`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric PeriodPair Set Topology
open scoped ModularForm Real UpperHalfPlane

open UpperHalfPlane PaperLib.UpperHalfPlane

namespace UpperHalfPlane
export PaperLib.UpperHalfPlane (appellPhi1 appellPhi2 appellPhiStar theta00 theta00_add_half_tau
  theta01 theta01_add_half_tau theta10 theta10_add_half_tau theta11 theta11_add_half_tau)
end UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Series Re-Expression for Half-Integer Shifts -/

private lemma exp_int_mul_pi_I_eq (k : ℤ) :
    cexp (π * Complex.I * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [mul_comm (π * Complex.I) (k : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_inv_self (k : ℤ) : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma cexp_two_pi_I_add_half (z : ℂ) :
    cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
  rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma cexp_two_pi_I_shift_eq (m : ℕ) (ℓ : ℤ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (2 * π * Complex.I * (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) =
      (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) := by
  rw [← exp_int_mul_pi_I_eq ℓ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private lemma appellPhi1_neg_half_half_term_eq (m : ℕ) (ℓ : ℤ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * (cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) *
        ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
          (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) +
        2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
          (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
          ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (2 * π * Complex.I * (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
          cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) =
      cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by
  rw [cexp_two_pi_I_shift_eq m ℓ τ z j]
  have hexp : cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) *
        ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
          (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) +
        2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
          (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
          ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ : ℂ)) =
      cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp]; ring

/-- Unconditional summability of the re-expressed series for
$\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ with $a = m / 2$ and
$b = \ell / 2$. -/
theorem summable_appellPhi1_neg_half_half_series (m : ℕ) (ℓ : ℤ) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
      (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) := by
  let c : ℂ := cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
    cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)
  have hs := (summable_appellPhi1_term (-1) (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) τ
    (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
    (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)).mul_left c⁻¹
  refine hs.congr fun j ↦ ?_
  have hterm := appellPhi1_neg_half_half_term_eq m ℓ τ z j
  dsimp only [c] at hterm ⊢
  rw [hterm, inv_mul_cancel_left₀ hc]

/-- Unconditional series convergence of $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b,
z - a\tau - b, 0)$ with $a = m / 2$ and $b = \ell / 2$. -/
theorem hasSum_appellPhi1_neg_half_half_series (m : ℕ) (ℓ : ℤ) (τ : ℍ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))))
      (τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0) := by
  have h := hasSum_appellPhi1 (-1) (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) τ
    (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0
  refine h.congr_fun fun j ↦ ?_
  simpa only [mul_zero, Complex.exp_zero, one_mul] using
    (appellPhi1_neg_half_half_term_eq m ℓ τ z j).symm

/-- Unconditional series re-expression of $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b,
z - a\tau - b, 0)$ with $a = m / 2$ and $b = \ell / 2$. -/
theorem appellPhi1_neg_half_half_series_eq (m : ℕ) (ℓ : ℤ) (τ : ℍ) (z : ℂ) :
    τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        ∑' j : ℤ, (-1 : ℂ) ^ j *
          cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) := by
  rw [← (hasSum_appellPhi1_neg_half_half_series m ℓ τ z).tsum_eq, tsum_mul_left]

/-! ### 2. Alternating Combination of $\Phi_1$ and $\Phi_2$ and Parity Reduction -/

private lemma neg_one_pow_of_even_add_one_mul {m : ℕ} {ℓ : ℤ} (hcond : Even (((m : ℤ) + 1) * ℓ)) :
    (-1 : ℂ) ^ ℓ = ((-1 : ℂ) ^ ℓ) ^ m := by
  obtain ⟨k, hk⟩ := hcond
  have hprod : (-1 : ℂ) ^ (((m : ℤ) + 1) * ℓ) = 1 := by
    rw [hk, show k + k = 2 * k by ring, zpow_mul]; norm_num
  have hsplit : (-1 : ℂ) ^ (((m : ℤ) + 1) * ℓ) = ((-1 : ℂ) ^ ℓ) ^ m * (-1 : ℂ) ^ ℓ := by
    rw [show ((m : ℤ) + 1) * ℓ = ℓ * (m : ℤ) + ℓ by ring, zpow_add₀ (by norm_num),
      zpow_mul, zpow_natCast]
  rw [hsplit] at hprod
  calc (-1 : ℂ) ^ ℓ = 1 * (-1 : ℂ) ^ ℓ := (one_mul _).symm
    _ = (((-1 : ℂ) ^ ℓ) ^ m * (-1 : ℂ) ^ ℓ) * (-1 : ℂ) ^ ℓ := by rw [hprod]
    _ = ((-1 : ℂ) ^ ℓ) ^ m * ((-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ) := by ring
    _ = ((-1 : ℂ) ^ ℓ) ^ m := by
        rw [← zpow_add₀ (by norm_num), show ℓ + ℓ = 2 * ℓ by ring, zpow_mul]; norm_num

private lemma appellPhi2_neg_half_half_reindexed_term_eq (m : ℕ) (ℓ : ℤ)
    (hcond : Even (((m : ℤ) + 1) * ℓ)) (τ : ℍ) (z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ m * (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * -z) *
        ((-1 : ℂ) ^ (-j - (m : ℤ)) *
          cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
            π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
              ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * -z) *
            cexp (2 * π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) + (m : ℂ) / 2) * (τ : ℂ))))) =
      cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        (-((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
          ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ m /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))))) := by
  set u := (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hden : 1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * -z) *
      cexp (2 * π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) =
      -(1 - u) / u := by
    have h1 : cexp (2 * π * Complex.I * -z) = (cexp (2 * π * Complex.I * z))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have h2 : cexp (2 * π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) =
        (cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hinv : (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * -z) *
        cexp (2 * π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) = u⁻¹ := by
      dsimp only [u]
      rw [mul_inv, mul_inv, neg_one_zpow_inv_self, h1, h2]
    rw [hinv]; field_simp [hu]; ring
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (-j - (m : ℤ)) = (-1 : ℂ) ^ j := by
    rw [← zpow_natCast (-1 : ℂ) m, ← zpow_add₀ (by norm_num),
      show (m : ℤ) + (-j - (m : ℤ)) = -j by ring, zpow_neg, neg_one_zpow_inv_self]
  have hum : u ^ m = (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * (m : ℂ) * z) *
      cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) := by
    dsimp only [u]
    have h1 : cexp (2 * π * Complex.I * z) ^ m = cexp (2 * π * Complex.I * (m : ℂ) * z) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have h2 : cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) ^ m =
        cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [mul_pow, mul_pow, ← neg_one_pow_of_even_add_one_mul hcond, h1, h2]
  have hexp : cexp (π * Complex.I * -z) *
      cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
        π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
          ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) * u =
      (-1 : ℂ) ^ ℓ * (cexp (π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
        (cexp (2 * π * Complex.I * (m : ℂ) * z) *
          cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by
    dsimp only [u]
    have hpull : cexp (π * Complex.I * -z) *
        cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
          π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
            ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) *
        ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) =
        (-1 : ℂ) ^ ℓ * (cexp (π * Complex.I * -z) *
          cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
            π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
              ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) *
          (cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by ring
    rw [hpull]; congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hden, div_div_eq_mul_div, div_neg]
  calc (-1 : ℂ) ^ m * (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * -z) *
        -((-1 : ℂ) ^ (-j - (m : ℤ)) *
          cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
            π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
              ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) * u / (1 - u)))
      = cexp (π * Complex.I * ((ℓ : ℂ) / 2)) * cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) *
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (-j - (m : ℤ))) *
          (-(cexp (π * Complex.I * -z) *
            cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * -z +
              π * Complex.I * (((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
                ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) * u) / (1 - u)) := by ring
    _ = cexp (π * Complex.I * ((ℓ : ℂ) / 2)) * cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) *
          (-1 : ℂ) ^ j *
          (-((-1 : ℂ) ^ ℓ * (cexp (π * Complex.I * z) *
            cexp (2 * π * Complex.I * (j : ℂ) * z +
              π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
            (cexp (2 * π * Complex.I * (m : ℂ) * z) *
              cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))))) /
            (1 - u)) := by rw [hsign, hexp]
    _ = cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
          cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
          (-((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) * u ^ m / (1 - u))) := by
        rw [hum]; ring

private lemma appellPhi2_neg_half_half_reindexed_eq (m : ℕ) (ℓ : ℤ)
    (hcond : Even (((m : ℤ) + 1) * ℓ)) (τ : ℍ) (z : ℂ) :
    (-1 : ℂ) ^ m * τ.appellPhi2 (-1) (1 / 2) (1 / 2)
        (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        ∑' j : ℤ, -((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
          ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ m /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by
  rw [appellPhi2_eq_appellPhi1_neg_swap,
    show -(z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) =
      -z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 by ring,
    show -(z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) =
      -z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2 by ring,
    appellPhi1_neg_half_half_series_eq m ℓ τ (-z)]
  let e : ℤ ≃ ℤ :=
    ⟨fun j ↦ -j - (m : ℤ), fun k ↦ -k - (m : ℤ),
      fun j ↦ by dsimp only; omega, fun k ↦ by dsimp only; omega⟩
  rw [← tsum_mul_left, ← tsum_mul_left, ← e.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun j ↦ appellPhi2_neg_half_half_reindexed_term_eq m ℓ hcond τ z j

private lemma one_sub_pow_div_one_sub {u : ℂ} (h : 1 - u ≠ 0) (m : ℕ) :
    (1 - u ^ m) / (1 - u) = ∑ k ∈ Finset.range m, u ^ k := by
  have hsum : (∑ k ∈ Finset.range m, u ^ k) * (1 - u) = 1 - u ^ m := by
    have hgeom := geom_sum_mul u m
    linear_combination -hgeom
  exact div_eq_of_eq_mul h hsum.symm

private lemma osp32_finite_sum_vanish_of_even {m : ℕ} {ℓ : ℤ}
    (hm : Even m) (hcond : Even (((m : ℤ) + 1) * ℓ)) (τ : ℍ) :
    ∑ k ∈ Finset.range m, (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) *
      cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ)) = 0 := by
  have hℓ : Even ℓ := (Int.even_mul.mp hcond).resolve_left (by
    obtain ⟨r, rfl⟩ := hm
    exact Int.not_even_iff_odd.mpr ⟨r, by push_cast; ring⟩)
  set A : ℂ := ∑ k ∈ Finset.range m, (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) *
    cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ))
  have hneg : A = -A := by
    dsimp only [A]
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hcast : (((m - 1 - k : ℕ) : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 =
        ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 := by
      have h1 : k ≤ m - 1 := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    have hsign : (-1 : ℂ) ^ ((ℓ + 1) * ((m - 1 - k : ℕ) : ℤ)) =
        -((-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ))) := by
      have hsub : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - (k : ℤ) := by omega
      obtain ⟨r, rfl⟩ := hm
      obtain ⟨s, rfl⟩ := hℓ
      rw [hsub, show (s + s + 1) * ((r + r : ℕ) - 1 - (k : ℤ)) =
          (2 * ((s * ((r : ℤ) + (r : ℤ) - 1)) + (r : ℤ) - 1 - (s + s + 1) * (k : ℤ)) + 1) +
            (s + s + 1) * (k : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num),
        show (-1 : ℂ) ^ (2 * (s * ((r : ℤ) + (r : ℤ) - 1) + (r : ℤ) - 1 -
          (s + s + 1) * (k : ℤ)) + 1) = -1 by
          rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num,
        neg_one_mul]
    rw [hcast, hsign, neg_mul]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * A = 0)).resolve_left two_ne_zero

/-- Evaluation of the alternating combination
$(\Phi_1^{(-)[1/2, 1/2]} + (-1)^m \Phi_2^{(-)[1/2, 1/2]})(\tau, z + a\tau + b, z - a\tau - b, 0)$
for $a = m / 2 \in \frac{1}{2}\mathbb{Z}_{\ge 0}$ and $b = \ell / 2 \in \frac{1}{2}\mathbb{Z}$
satisfying $2 \mid (m + 1)\ell$ and $z + a\tau + b \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem appellPhi1_add_sign_appellPhi2_neg_half_half_eq (m : ℕ) (ℓ : ℤ)
    (hcond : Even (((m : ℤ) + 1) * ℓ)) (τ : ℍ) {z : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 +
      (-1 : ℂ) ^ m * τ.appellPhi2 (-1) (1 / 2) (1 / 2)
        (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      if Even m then 0
      else -Complex.I * cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        (∑ k ∈ Finset.range m, (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) *
          cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ))) *
        τ.theta11 z := by
  have hs1 := summable_appellPhi1_neg_half_half_series m ℓ τ z
  have hs2 : Summable fun j : ℤ ↦ -((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
      π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
      ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ m /
      (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by
    have hc0 : cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (Complex.exp_ne_zero _)
    have hsraw := (summable_appellPhi1_neg_half_half_series m ℓ τ (-z)).mul_left
      ((-1 : ℂ) ^ m * (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * -z)))
    let e : ℤ ≃ ℤ :=
      ⟨fun j ↦ -j - (m : ℤ), fun k ↦ -k - (m : ℤ),
        fun j ↦ by dsimp only; omega, fun k ↦ by dsimp only; omega⟩
    have hsre := ((e.summable_iff).mpr hsraw).mul_left
      (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z))⁻¹
    refine hsre.congr fun j ↦ ?_
    have hstep := appellPhi2_neg_half_half_reindexed_term_eq m ℓ hcond τ z j
    have hstep' := congrArg ((cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
      cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z))⁻¹ * ·) hstep
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk, ← mul_assoc,
      inv_mul_cancel_left₀ hc0] using hstep'
  let term : ℕ → ℤ → ℂ := fun k j ↦
    cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
      cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) * (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
      cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ)) *
      ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
        ((j : ℂ) + ((((k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ))) * (2 * z) +
        2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
          ((j : ℂ) + ((((k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ))) ^ 2 *
          (τ : ℂ)))
  have hterm_summ : ∀ k ∈ Finset.range m, Summable (term k) := fun k _ ↦
    (summable_kacWakimotoAltTheta ((k : ℤ) + 1 / 2) (by norm_num) τ (2 * z)).mul_left _
  have hsum_eq : τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 +
      (-1 : ℂ) ^ m * τ.appellPhi2 (-1) (1 / 2) (1 / 2)
        (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      -Complex.I * cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        (∑ k ∈ Finset.range m, (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) *
          cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ))) *
        τ.theta11 z := by
    rw [appellPhi1_neg_half_half_series_eq m ℓ τ z,
      appellPhi2_neg_half_half_reindexed_eq m ℓ hcond τ z, ← mul_add, ← hs1.tsum_add hs2,
      ← tsum_mul_left]
    have hcongr : (∑' j : ℤ, cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
        cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) +
        -((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
            ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
              cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ m /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))))) =
        ∑' j : ℤ, ∑ k ∈ Finset.range m, term k j := by
      refine tsum_congr fun j ↦ ?_
      set u := (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))
      have h1u : 1 - u ≠ 0 := by
        dsimp only [u]; rw [← cexp_two_pi_I_shift_eq m ℓ τ z j]
        exact one_sub_exp_add_int_mul_ne_zero hz j
      rw [← neg_div, ← add_div,
        show (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) +
          -((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) * u ^ m) =
          (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) * (1 - u ^ m) by ring,
        mul_div_assoc, one_sub_pow_div_one_sub h1u m, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term, u]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← zpow_natCast ((-1 : ℂ) ^ ℓ) k, ← zpow_mul]
      have hexp : cexp (π * Complex.I * ((m : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
          (cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) *
            (cexp ((k : ℕ) * (2 * π * Complex.I * z)) *
              cexp ((k : ℕ) * (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))))) =
          cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
            cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ)) *
            cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
              ((j : ℂ) + ((((k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ))) *
              (2 * z) + 2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) *
              ((j : ℂ) + ((((k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ))) ^ 2 *
              (τ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) * (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
        (-1 : ℂ) ^ j) * hexp
    rw [hcongr, Summable.tsum_finsetSum hterm_summ]
    have hinner : ∑ k ∈ Finset.range m, ∑' j : ℤ, term k j =
        ∑ k ∈ Finset.range m,
          cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
            cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) * (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ)) *
            (-Complex.I * (-1 : ℂ) ^ (k : ℤ) * τ.theta11 z) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]
      rw [tsum_mul_left, ← kacWakimotoAltTheta_def, kacWakimotoAltTheta_half_add_int (k : ℤ) τ z]
    rw [hinner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℂ) ^ (ℓ * (k : ℤ)) * (-1 : ℂ) ^ (k : ℤ) =
        (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    linear_combination (cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
      cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
      cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ)) *
      (-Complex.I) * τ.theta11 z) * hpow
  rw [hsum_eq]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]
    rw [osp32_finite_sum_vanish_of_even hm hcond τ, mul_zero, zero_mul]
  · simp only [hm, ↓reduceIte]

private lemma notMem_I_lattice_of_re_Ioo {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    z ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hmn
  have hre : (n : ℝ) = z.re := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hmn
  have hn0 : 0 < n := by exact_mod_cast (hre.symm ▸ hz0 : (0 : ℝ) < n)
  have hn1 : n < 1 := by exact_mod_cast (hre.symm ▸ hz1 : (n : ℝ) < 1)
  omega

private lemma notMem_I_lattice_of_neg_re_Ioo {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    z ∉ UpperHalfPlane.I.periodPair.lattice := fun h ↦
  notMem_I_lattice_of_re_Ioo (z := -z) (by simp [hz1]) (by simp; linarith)
    (UpperHalfPlane.I.periodPair.lattice.neg_mem h)

private lemma ofReal_add_mul_I_notMem_I_lattice {x : ℝ} (y : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) :
    (x : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
  notMem_I_lattice_of_re_Ioo (by simpa [coe_I] using hx0) (by simpa [coe_I] using hx1)

/-- Sharpness witness for the parity condition $2 \mid (m + 1)\ell$: at $m = 2$, $\ell = 1$
($a = 1$, $b = 1/2$), $\tau = i$, and $z = 1/3$, one has $\neg\,\mathrm{Even}((2 + 1) \cdot 1)$
and $\mathrm{Even}(2)$, yet $(\Phi_1^{(-)[1/2, 1/2]} + (-1)^2 \Phi_2^{(-)[1/2, 1/2]})(i,
1/3 + i + 1/2, 1/3 - i - 1/2, 0) = \Phi^{(-)[1/2, 1/2]\ast}(i, 1/3 + i + 1/2, 1/3 - i - 1/2, 0)
\neq 0$. -/
theorem appellPhiStar_neg_half_half_odd_cond_ne_zero :
    ¬ Even (((2 : ℤ) + 1) * 1) ∧
    Even (2 : ℕ) ∧
    (1 / 3 : ℂ) + ((2 : ℕ) : ℂ) / 2 * (UpperHalfPlane.I : ℂ) + ((1 : ℤ) : ℂ) / 2 ∉
      UpperHalfPlane.I.periodPair.lattice ∧
    UpperHalfPlane.I.appellPhi1 (-1) (1 / 2) (1 / 2)
        ((1 / 3 : ℂ) + ((2 : ℕ) : ℂ) / 2 * (UpperHalfPlane.I : ℂ) + ((1 : ℤ) : ℂ) / 2)
        ((1 / 3 : ℂ) - ((2 : ℕ) : ℂ) / 2 * (UpperHalfPlane.I : ℂ) - ((1 : ℤ) : ℂ) / 2) 0 +
      (-1 : ℂ) ^ (2 : ℕ) * UpperHalfPlane.I.appellPhi2 (-1) (1 / 2) (1 / 2)
        ((1 / 3 : ℂ) + ((2 : ℕ) : ℂ) / 2 * (UpperHalfPlane.I : ℂ) + ((1 : ℤ) : ℂ) / 2)
        ((1 / 3 : ℂ) - ((2 : ℕ) : ℂ) / 2 * (UpperHalfPlane.I : ℂ) - ((1 : ℤ) : ℂ) / 2) 0 =
      UpperHalfPlane.I.appellPhiStar (-1) (1 / 2) (1 / 2)
        (1 / 3 + (UpperHalfPlane.I : ℂ) + 1 / 2) (1 / 3 - (UpperHalfPlane.I : ℂ) - 1 / 2) 0 ∧
    UpperHalfPlane.I.appellPhiStar (-1) (1 / 2) (1 / 2)
      (1 / 3 + (UpperHalfPlane.I : ℂ) + 1 / 2) (1 / 3 - (UpperHalfPlane.I : ℂ) - 1 / 2) 0 ≠ 0 := by
  have hz₁ : (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2 ∉
      UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2 =
      ((5 / 6 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 1 (by norm_num) (by norm_num)
  have hz₂ : (1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2 ∉
      UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2 =
      -(((1 / 6 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ)) by push_cast; ring]
    intro h
    have h' := UpperHalfPlane.I.periodPair.lattice.neg_mem h
    rw [neg_neg] at h'
    exact ofReal_add_mul_I_notMem_I_lattice 1 (by norm_num) (by norm_num) h'
  have hz₁₂ : (((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2 ∉
      UpperHalfPlane.I.periodPair.lattice := by
    rw [show (((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
        ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2 =
      ((1 / 3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 0 (by norm_num) (by norm_num)
  have hsum : ((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2) ∉ UpperHalfPlane.I.periodPair.lattice := by
    rw [show ((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
        ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2) =
      ((2 / 3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 0 (by norm_num) (by norm_num)
  have hdiff : (((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) -
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2 ∉
      UpperHalfPlane.I.periodPair.lattice := by
    rw [show (((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) -
        ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2 =
      ((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 1 (by norm_num) (by norm_num)
  have hθ₁ : UpperHalfPlane.I.theta11 ((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hz₁
  have hθ₂ : UpperHalfPlane.I.theta11 ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hz₂
  have hθ₁₂ : UpperHalfPlane.I.theta11 ((((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hz₁₂
  have hθs : UpperHalfPlane.I.theta11 (((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) +
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hsum
  have hθd : UpperHalfPlane.I.theta11 ((((1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) + 1 / 2) -
      ((1 / 3 : ℂ) - (UpperHalfPlane.I : ℂ) - 1 / 2)) / 2) ≠ 0 :=
    mt (theta11_eq_zero_iff _ _).mp hdiff
  have hηI : η (UpperHalfPlane.I : ℂ) ≠ 0 := ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos
  have heq := appellPhiStar_neg_half_half_eq UpperHalfPlane.I hz₁ hz₂ hz₁₂
  refine ⟨by decide, even_two, by simpa using hz₁, ?_, ?_⟩
  · rw [appellPhiStar_def]; norm_num
  · rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 3 hηI)) hθs) hθd) (mul_ne_zero (mul_ne_zero hθ₁ hθ₂) hθ₁₂)

/-! ### 3. Explicit Formula for Odd Half-Integer Shifts -/

/-- Explicit evaluation of $\Phi_1^{(-)[1/2, 1/2]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ for
$a = m / 2 \in \frac{1}{2}\mathbb{N}_{\mathrm{odd}}$ (`hm : Odd m`), $b = \ell / 2 \in
\frac{1}{2}\mathbb{Z}$, and $z, z + a\tau + b \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem appellPhi1_neg_half_half_odd_shift_eq (m : ℕ) (hm : Odd m) (ℓ : ℤ) (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice)
    (hz₁ : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      Complex.I / 2 * (η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) *
          τ.theta11 ((m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) /
          (τ.theta11 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) *
            τ.theta11 (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) * τ.theta11 z)) -
        Complex.I / 2 * cexp (π * Complex.I * ((ℓ : ℂ) / 2)) *
          cexp (π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          (∑ k ∈ Finset.range m, (-1 : ℂ) ^ ((ℓ + 1) * (k : ℤ)) *
            cexp (-π * Complex.I * ((k : ℂ) - (m : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ))) *
          τ.theta11 z := by
  have hcond : Even (((m : ℤ) + 1) * ℓ) := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨((k : ℤ) + 1) * ℓ, by push_cast; ring⟩
  have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
  have hsub := appellPhi1_add_sign_appellPhi2_neg_half_half_eq m ℓ hcond τ hz₁
  simp only [hnot, ↓reduceIte, hm.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at hsub
  have hz₂ : z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice := fun hmem ↦ by
    apply hz₁
    rw [show z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 =
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) + ((m : ℤ) * (τ : ℂ) + (ℓ : ℂ)) by
        push_cast; ring]
    exact τ.periodPair.lattice.add_mem hmem (intCast_mul_add_intCast_mem_lattice_periodPair τ m ℓ)
  have hz₁₂ : ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) / 2 ∉ τ.periodPair.lattice := by
    simpa only [show ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) / 2 = z by ring] using hz
  have hsum := appellPhiStar_neg_half_half_eq τ hz₁ hz₂ hz₁₂
  rw [appellPhiStar_def,
    show ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) / 2 = z by ring,
    show (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) = 2 * z by ring,
    show ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) -
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) / 2 =
      (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 by ring] at hsum
  linear_combination (hsub + hsum) / 2

/-! ### 4. Four Explicit Series Evaluations via Mumford Theta Functions -/

private lemma osp32_alt_half_summand_eq (n : ℕ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      cexp (π * Complex.I * (((0 : ℤ) : ℂ) / 2)) *
        cexp (π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)) *
        cexp (π * Complex.I * z) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ (0 : ℤ) * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + ((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)))) := by
  set den := 1 - cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))
  have hnum : cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hden : cexp (2 * π * Complex.I * ((j : ℂ) + ((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)) =
      cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)) := by
    congr 2; push_cast; ring
  simp only [Int.cast_zero, zero_div, mul_zero, Complex.exp_zero, one_mul, zpow_zero, hden]
  change cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den) =
    cexp (π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)) * cexp (π * Complex.I * z) *
      ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ)) * (τ : ℂ)) / den)
  calc cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den)
      = (-1 : ℂ) ^ j * (cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
          cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) / den := by ring
    _ = _ := by rw [hnum]; ring

/-- Unconditional summability of the half-shifted alternating series. -/
theorem summable_osp32_alt_half_shift (n : ℕ) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) := by
  have hs := ((summable_appellPhi1_neg_half_half_series (2 * n + 1) 0 τ z).mul_left
    (cexp (π * Complex.I * (((0 : ℤ) : ℂ) / 2)) *
      cexp (π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) * (τ : ℂ)) *
      cexp (π * Complex.I * z))).mul_left
    (cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)))⁻¹
  refine hs.congr fun j ↦ ?_
  rw [← osp32_alt_half_summand_eq, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

private lemma continuousAt_tsum_osp32_alt_half (n : ℕ) (τ : ℍ) {z₀ : ℂ}
    (hz₀ : z₀ + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    ContinuousAt (fun z : ℂ ↦ ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) z₀ := by
  let S : ℝ := |z₀.im| + 1
  let S₁ : ℝ := S + τ.im / 2
  let S' : ℝ := (τ.im + 2 * S) / 2
  let C : ℝ := Real.exp (π * S)
  let u : ℤ → ℝ := fun j ↦ C * Real.exp (-π * (τ.im * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|))
  have hu : Summable u := by
    simpa only [u, pow_zero, one_mul, Int.cast_abs] using
      (summable_pow_mul_jacobiTheta₂_term_bound S' τ.im_pos 0).mul_left C
  let d : ℤ → ℂ → ℂ := fun j z ↦ 1 - cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))
  have hd_eq : ∀ j z, d j z = 1 - cexp (2 * π * Complex.I * (z + (τ : ℂ) / 2)) *
      cexp (2 * π * Complex.I * ((j + (n : ℤ) : ℤ) : ℂ) * (τ : ℂ)) := fun j z ↦ by
    dsimp only [d]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  have hd_ne : ∀ j : ℤ, d j z₀ ≠ 0 := fun j ↦ by
    rw [hd_eq]; exact one_sub_exp_add_int_mul_ne_zero hz₀ (j + n)
  obtain ⟨N, hN⟩ := exists_nat_ge ((S₁ + 1) / τ.im + n)
  let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hd_ev : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ F, ‖d j z₀‖ / 2 ≤ ‖d j z‖ := by
    rw [Finset.eventually_all]; intro j _
    exact ((by dsimp only [d]; fun_prop : Continuous (d j)).norm.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr (hd_ne j))))).mono fun _ h ↦ h.le
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hd_ev.and (Metric.ball_mem_nhds z₀ one_pos))
  let c : ℝ := min (1 / 2) (F.inf' ⟨0, by simp [F]⟩ fun j ↦ ‖d j z₀‖ / 2)
  have hc_pos : 0 < c := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ ↦
    half_pos (norm_pos_iff.mpr (hd_ne j)))
  have him_le : ∀ z ∈ Metric.ball z₀ 1, |z.im| ≤ S := fun z hz ↦ by
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hadd := abs_add_le (z.im - z₀.im) z₀.im; rw [sub_add_cancel] at hadd; linarith
  have hexp_ge : (2 : ℝ) < Real.exp (2 * π) := by
    have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
    linarith [Real.add_one_lt_exp (by positivity : (2 * π : ℝ) ≠ 0)]
  have hden_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ j : ℤ, c ≤ ‖d j z‖ := fun z hz j ↦ by
    have hzb := hδball hz
    by_cases hjF : j ∈ F
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ hjF).trans (hzb.1 j hjF))
    · have hjN : (N : ℝ) ≤ |(j : ℝ)| := by
        simp only [F, Finset.mem_Icc, not_and, not_le] at hjF
        rcases lt_or_ge j (-(N : ℤ)) with hjlt | hjge
        · rw [abs_of_neg (by exact_mod_cast (by omega : j < 0))]
          exact (by exact_mod_cast Int.lt_neg_of_lt_neg hjlt : ((N : ℤ) : ℝ) < -((j : ℤ) : ℝ)).le
        · exact (by exact_mod_cast (hjF hjge).le : (N : ℝ) ≤ j).trans (le_abs_self _)
      have hk : (S₁ + 1) / τ.im ≤ |((j + (n : ℤ) : ℤ) : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (j : ℝ) (-(n : ℝ))
        simp only [abs_neg, sub_neg_eq_add, Int.cast_add, Int.cast_natCast] at htri ⊢
        linarith [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hge1 : 1 / 2 ≤ ‖d j z‖ := by
        rw [hd_eq]
        set w := cexp (2 * π * Complex.I * (z + (τ : ℂ) / 2)) *
          cexp (2 * π * Complex.I * ((j + (n : ℤ) : ℤ) : ℂ) * (τ : ℂ))
        have hnorm : ‖w‖ = Real.exp (-2 * π * (z.im + τ.im / 2 +
            ((j + (n : ℤ) : ℤ) : ℝ) * τ.im)) := by
          dsimp only [w]
          rw [← Complex.exp_add, Complex.norm_exp,
            show (2 * π * Complex.I * (z + (τ : ℂ) / 2) +
                2 * π * Complex.I * ((j + (n : ℤ) : ℤ) : ℂ) * (τ : ℂ)).re =
              -2 * π * (z.im + τ.im / 2 + ((j + (n : ℤ) : ℤ) : ℝ) * τ.im) by
              simp [Complex.add_im, Complex.mul_im, coe_im]; ring]
        have h1 : |z.im + τ.im / 2| ≤ S₁ :=
          (abs_add_le _ _).trans (add_le_add (him_le z hzb.2)
            (by rw [abs_of_pos (half_pos τ.im_pos)]))
        have hmul : S₁ + 1 ≤ |((j + (n : ℤ) : ℤ) : ℝ)| * τ.im := (div_le_iff₀ τ.im_pos).mp hk
        rcases le_or_gt 0 ((j + (n : ℤ) : ℤ) : ℝ) with hk0 | hk0
        · rw [abs_of_nonneg hk0] at hmul
          have hw : ‖w‖ ≤ 1 / 2 := by
            rw [hnorm]
            have hexp1 : Real.exp (-2 * π * (z.im + τ.im / 2 +
                ((j + (n : ℤ) : ℤ) : ℝ) * τ.im)) ≤ Real.exp (-(2 * π)) :=
              Real.exp_le_exp.mpr
                (by have := (neg_le_abs (z.im + τ.im / 2)).trans h1; nlinarith [Real.pi_pos])
            refine hexp1.trans ?_
            rw [Real.exp_neg]
            exact (inv_anti₀ (by norm_num) hexp_ge.le).trans_eq (by norm_num)
          exact (by rw [norm_one]; linarith : 1 / 2 ≤ ‖(1 : ℂ)‖ - ‖w‖).trans
            (norm_sub_norm_le _ _)
        · rw [abs_of_neg hk0] at hmul
          have hw : 2 ≤ ‖w‖ := by
            rw [hnorm]
            have hexp2 : Real.exp (2 * π) ≤ Real.exp (-2 * π * (z.im + τ.im / 2 +
                ((j + (n : ℤ) : ℤ) : ℝ) * τ.im)) :=
              Real.exp_le_exp.mpr
                (by have := (le_abs_self (z.im + τ.im / 2)).trans h1; nlinarith [Real.pi_pos])
            linarith
          exact (by rw [norm_one]; linarith : 1 / 2 ≤ ‖w‖ - ‖(1 : ℂ)‖).trans
            ((norm_sub_norm_le _ _).trans (norm_sub_rev _ _).le)
      exact (min_le_left _ _).trans hge1
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / d j z) (Metric.ball z₀ δ) := by
    refine continuousOn_tsum (u := fun j ↦ c⁻¹ * u j) (fun j ↦ ?_) (hu.mul_left c⁻¹)
      fun j z hz ↦ ?_
    · exact ContinuousOn.div (by fun_prop) (by dsimp only [d]; fun_prop)
        fun z hz' ↦ norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hden_ge z hz' j))
    · rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, div_eq_inv_mul]
      have hnum : ‖cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ ≤ u j := by
        rw [Complex.norm_exp,
          show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
              π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
            Complex.I * (((2 * π * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) * z +
              ((π * ((j : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (τ : ℂ)) by push_cast; ring,
          Complex.I_mul_re, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, coe_im]
        rw [show -((2 * π * ((j : ℝ) + 1 / 2)) * z.im + π * ((j : ℝ) + 1 / 2) ^ 2 * τ.im) =
            -2 * π * ((j : ℝ) + 1 / 2) * z.im - π * ((j : ℝ) + 1 / 2) ^ 2 * τ.im by ring]
        dsimp only [u, C]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hS : |z.im| ≤ S := him_le z (hδball hz).2
        have hlin : -(2 * π * ((j : ℝ) + 1 / 2) * z.im) ≤
            2 * π * (|(j : ℝ)| + 1 / 2) * S := by
          have h1 : -(2 * π * ((j : ℝ) + 1 / 2) * z.im) ≤ |2 * π * ((j : ℝ) + 1 / 2) * z.im| :=
            neg_le_abs _
          have h2 : |((j : ℝ) + 1 / 2)| ≤ |(j : ℝ)| + 1 / 2 :=
            (abs_add_le _ _).trans (by norm_num)
          calc -(2 * π * ((j : ℝ) + 1 / 2) * z.im)
              ≤ |2 * π * ((j : ℝ) + 1 / 2) * z.im| := h1
            _ = 2 * π * |((j : ℝ) + 1 / 2)| * |z.im| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
            _ ≤ 2 * π * (|(j : ℝ)| + 1 / 2) * S :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hS
                  (abs_nonneg _) (by positivity)
        calc -2 * π * ((j : ℝ) + 1 / 2) * z.im - π * ((j : ℝ) + 1 / 2) ^ 2 * τ.im
            = -(2 * π * ((j : ℝ) + 1 / 2) * z.im) - π * (τ.im * (j : ℝ) ^ 2) +
                π * (-(j : ℝ)) * τ.im - π * τ.im / 4 := by ring
          _ ≤ 2 * π * (|(j : ℝ)| + 1 / 2) * S - π * (τ.im * (j : ℝ) ^ 2) +
                π * |(j : ℝ)| * τ.im - 0 := by
              have hτ0 : 0 ≤ π * τ.im / 4 := by positivity
              have hj_neg : -(j : ℝ) ≤ |(j : ℝ)| := neg_le_abs (j : ℝ)
              gcongr
          _ = π * S + -π * (τ.im * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|) := by
                dsimp only [S']; ring
      exact mul_le_mul (inv_anti₀ hc_pos (hden_ge z hz j)) hnum (norm_nonneg _)
        (inv_nonneg.mpr hc_pos.le)
  exact hcont.continuousAt (Metric.ball_mem_nhds z₀ hδpos)

private lemma tsum_osp32_alt_half_shift_of_notMem (n : ℕ) (τ : ℍ) {z : ℂ}
    (hz0 : z ∉ τ.periodPair.lattice) (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        ((-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta00 z * τ.theta10 z / τ.theta01 z) -
          Complex.I * (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
            τ.theta11 z) := by
  have hz₁ : z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 ∉
      τ.periodPair.lattice := fun hmem ↦ by
    apply hz
    have heq : z + (τ : ℂ) / 2 =
        (z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2) +
          ((((-n : ℤ) : ℂ) * (τ : ℂ) + ((0 : ℤ) : ℂ))) := by push_cast; ring
    rw [heq]
    exact τ.periodPair.lattice.add_mem hmem
      (intCast_mul_add_intCast_mem_lattice_periodPair τ (-n) 0)
  have hodd := appellPhi1_neg_half_half_odd_shift_eq (2 * n + 1) ⟨n, by ring⟩ 0 τ hz0 hz₁
  have hlhs : τ.appellPhi1 (-1) (1 / 2) (1 / 2)
      (z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2)
      (z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2) 0 =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
        ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) := by
    rw [appellPhi1_neg_half_half_series_eq (2 * n + 1) 0 τ z, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun j ↦ (osp32_alt_half_summand_eq n τ z j).symm
  have hθn0 : τ.theta11 (((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2) =
      -Complex.I * (-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) *
        (τ : ℂ)) * τ.theta01 0 := by
    have h11 := theta11_add_half_tau τ 0
    simp only [zero_add] at h11
    rw [show ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 =
        (τ : ℂ) / 2 + (n : ℤ) * (τ : ℂ) + (0 : ℤ) by push_cast; ring,
      theta11_add_int_mul_tau_add_int, h11, add_zero, zpow_natCast]
    have hpull : (-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * ((τ : ℂ) / 2)) *
        (-Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * 0) * τ.theta01 0) =
      -Complex.I * (-1 : ℂ) ^ n * (cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * ((τ : ℂ) / 2)) *
        cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * 0)) * τ.theta01 0 := by ring
    rw [hpull, ← Complex.exp_add]; congr 3; push_cast; ring
  have hθp : τ.theta11 (z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2) =
      -Complex.I * (-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) *
        (τ : ℂ) - π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z := by
    rw [show z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 =
        (z + (τ : ℂ) / 2) + (n : ℤ) * (τ : ℂ) + (0 : ℤ) by push_cast; ring,
      theta11_add_int_mul_tau_add_int, theta11_add_half_tau, add_zero, zpow_natCast]
    have hpull : (-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * (z + (τ : ℂ) / 2)) *
        (-Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * τ.theta01 z) =
      -Complex.I * (-1 : ℂ) ^ n * (cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * (z + (τ : ℂ) / 2)) *
        cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z)) * τ.theta01 z := by ring
    rw [hpull, ← Complex.exp_add]; congr 3; push_cast; ring
  have hθm : τ.theta11 (z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2) =
      Complex.I * (-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) *
        (τ : ℂ) + π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z := by
    rw [← neg_neg (z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2),
      theta11_neg,
      show -(z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2) =
        (-z + (τ : ℂ) / 2) + (n : ℤ) * (τ : ℂ) + (0 : ℤ) by push_cast; ring,
      theta11_add_int_mul_tau_add_int, theta11_add_half_tau, theta01_neg, add_zero, zpow_natCast]
    have hpull : -((-1 : ℂ) ^ n * cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * (-z + (τ : ℂ) / 2)) *
        (-Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * -z) * τ.theta01 z)) =
      Complex.I * (-1 : ℂ) ^ n * (cexp (-π * Complex.I * ((n : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((n : ℤ) : ℂ) * (-z + (τ : ℂ) / 2)) *
        cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * -z)) * τ.theta01 z := by ring
    rw [hpull, ← Complex.exp_add]; congr 3; push_cast; ring
  have hθ11 : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz0
  have hθ01 : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
  have hpow2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsum_k : (∑ k ∈ Finset.range (2 * n + 1), (-1 : ℂ) ^ (((0 : ℤ) + 1) * (k : ℤ)) *
      cexp (-π * Complex.I * ((k : ℂ) - ((2 * n + 1 : ℕ) : ℂ) / 2 + 1 / 2) ^ 2 * (τ : ℂ))) =
      ∑ k ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [zero_add, one_mul, zpow_natCast]
    congr 2; push_cast; ring
  rw [hlhs, hθn0, hθp, hθm, theta11_two_mul_mul_eta_cube τ z, hsum_k] at hodd
  simp only [Int.cast_zero, zero_div, mul_zero, Complex.exp_zero, mul_one] at hodd
  have hexp_den : cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) -
        π * Complex.I * (2 * (n : ℂ) + 1) * z) *
      cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) +
        π * Complex.I * (2 * (n : ℂ) + 1) * z) =
      cexp (-2 * π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hden_simp : (-Complex.I * (-1 : ℂ) ^ n *
        cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) -
          π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z) *
        (Complex.I * (-1 : ℂ) ^ n *
          cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) +
            π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z) =
      cexp (-2 * π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) *
        τ.theta01 z ^ 2 := by
    calc _ = (-Complex.I * Complex.I) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) -
              π * Complex.I * (2 * (n : ℂ) + 1) * z) *
              cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) +
                π * Complex.I * (2 * (n : ℂ) + 1) * z)) * τ.theta01 z ^ 2 := by ring
      _ = cexp (-2 * π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) *
            τ.theta01 z ^ 2 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, hpow2, hexp_den, one_mul, one_mul]
  have hterm1 : Complex.I / 2 * ((τ.theta00 z * τ.theta01 z * τ.theta10 z * τ.theta11 z) *
        (-Complex.I * (-1 : ℂ) ^ n *
          cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) * τ.theta01 0) /
        ((-Complex.I * (-1 : ℂ) ^ n *
          cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) -
            π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z) *
          (Complex.I * (-1 : ℂ) ^ n *
            cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ) +
              π * Complex.I * (2 * (n : ℂ) + 1) * z) * τ.theta01 z) * τ.theta11 z)) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
        (1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
          ((-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta00 z * τ.theta10 z / τ.theta01 z))) := by
    rw [hden_simp]
    have hexp1 : cexp (-π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) =
        cexp (-2 * π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ) + 1 / 4) * (τ : ℂ)) *
          cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
          cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp1]
    field_simp [hθ11, hθ01, Complex.exp_ne_zero _]
    ring_nf; rw [Complex.I_sq]; ring
  have hexp2 : cexp (π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
        cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hterm1, hexp2] at hodd
  apply mul_left_cancel₀ (Complex.exp_ne_zero (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)))
  linear_combination hodd

/-- Half-shifted alternating evaluation: for $n \in \mathbb{N}$, $\tau \in \mathbb{H}$, and
$z + \tau/2 \notin \mathbb{Z}\tau + \mathbb{Z}$ (including $z \in \mathbb{Z}\tau + \mathbb{Z}$),
$\sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i (j + 1/2) z} q^{(j + 1/2)^2/2}}{1 - e^{2\pi i z}
q^{j + n + 1/2}} = \frac{1}{2} q^{n^2/2} \left( (-1)^n \theta_{01}(\tau, 0)
\frac{\theta_{00}(\tau, z)\theta_{10}(\tau, z)}{\theta_{01}(\tau, z)} - i \sum_{k=0}^{2n} (-1)^k
q^{-(k - n)^2/2} \theta_{11}(\tau, z) \right)$. -/
theorem tsum_osp32_alt_half_shift (n : ℕ) (τ : ℍ) {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        ((-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta00 z * τ.theta10 z / τ.theta01 z) -
          Complex.I * (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
            τ.theta11 z) := by
  by_cases hz0 : z ∉ τ.periodPair.lattice
  · exact tsum_osp32_alt_half_shift_of_notMem n τ hz0 hz
  · let lhs : ℂ → ℂ := fun w ↦ ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * w +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * w) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))
    let rhs : ℂ → ℂ := fun w ↦ 1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
      ((-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta00 w * τ.theta10 w / τ.theta01 w) -
        Complex.I * (∑ k ∈ Finset.range (2 * n + 1),
          (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
          τ.theta11 w)
    have hL : ContinuousAt lhs z := continuousAt_tsum_osp32_alt_half n τ hz
    have hθ01 : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
    have hR : ContinuousAt rhs z := by
      dsimp only [rhs]
      exact ContinuousAt.const_mul (ContinuousAt.sub
        (ContinuousAt.const_mul (ContinuousAt.div
          ((differentiable_theta00 τ).continuous.continuousAt.mul
            (differentiable_theta10 τ).continuous.continuousAt)
          (differentiable_theta01 τ).continuous.continuousAt hθ01) _)
        (ContinuousAt.const_mul (differentiable_theta11 τ).continuous.continuousAt _)) _
    have hev_not0 : ∀ᶠ w in 𝓝[≠] z, w ∉ τ.periodPair.lattice := by
      filter_upwards [nhdsWithin_le_nhds (τ.periodPair.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with w hw hne
      exact fun h ↦ hw ⟨h, hne⟩
    have hopen : IsOpen {w : ℂ | w + (τ : ℂ) / 2 ∉ τ.periodPair.lattice} :=
      τ.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
    have hev_notτ : ∀ᶠ w in 𝓝[≠] z, w + (τ : ℂ) / 2 ∉ τ.periodPair.lattice :=
      nhdsWithin_le_nhds (hopen.mem_nhds hz)
    have hev_eq : ∀ᶠ w in 𝓝[≠] z, lhs w = rhs w := (hev_not0.and hev_notτ).mono fun w hw ↦
      tsum_osp32_alt_half_shift_of_notMem n τ hw.1 hw.2
    exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_eq.mono fun _ h ↦ h.symm))

private lemma osp32_pos_half_summand_eq (n : ℕ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      Complex.I * (cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
        (1 + cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) := by
  set den := 1 + cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))
  have hnum : cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      Complex.I * (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
        π / 2 * Complex.I + π * Complex.I * (j : ℂ) +
        (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_int_mul_pi_I_eq]
  rw [hnum, cexp_two_pi_I_add_half, neg_mul, sub_neg_eq_add]
  change (-1 : ℂ) ^ j * (Complex.I * (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) / den =
    Complex.I * (cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den)
  calc (-1 : ℂ) ^ j * (Complex.I * (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) / den
      = Complex.I * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
          cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den := by ring
    _ = _ := by rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow, mul_one, mul_div_assoc]

/-- Unconditional summability of the half-shifted non-alternating series. -/
theorem summable_osp32_pos_half_shift (n : ℕ) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) := by
  have hs := (summable_osp32_alt_half_shift n τ (z + 1 / 2)).mul_left (-Complex.I)
  refine hs.congr fun j ↦ ?_
  rw [osp32_pos_half_summand_eq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Half-shifted non-alternating evaluation: for $n \in \mathbb{N}$, $\tau \in \mathbb{H}$, and
$z + (1 + \tau)/2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\sum_{j \in \mathbb{Z}} \frac{e^{2\pi i (j + 1/2) z} q^{(j + 1/2)^2/2}}{1 + e^{2\pi i z}
q^{j + n + 1/2}} = \frac{1}{2} q^{n^2/2} \left( -i (-1)^n \theta_{01}(\tau, 0)
\frac{\theta_{01}(\tau, z)\theta_{11}(\tau, z)}{\theta_{00}(\tau, z)} + \sum_{k=0}^{2n} (-1)^k
q^{-(k - n)^2/2} \theta_{10}(\tau, z) \right)$. -/
theorem tsum_osp32_pos_half_shift (n : ℕ) (τ : ℍ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    (∑' j : ℤ,
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * (-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta01 z * τ.theta11 z / τ.theta00 z) +
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
            τ.theta10 z) := by
  have hz' : (z + 1 / 2) + (τ : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rwa [show (z + 1 / 2) + (τ : ℂ) / 2 = z + (1 + (τ : ℂ)) / 2 by ring]
  have h1 := tsum_osp32_alt_half_shift n τ hz'
  rw [theta00_add_half, theta01_add_half, theta10_add_half, theta11_add_half] at h1
  have hlhs : (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      Complex.I * ∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
        (1 + cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ osp32_pos_half_summand_eq n τ z j
  rw [hlhs] at h1
  have h2 := congrArg (-Complex.I * ·) h1
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
  rw [h2]; ring_nf; simp [Complex.I_sq]; ring

private lemma osp32_alt_int_summand_eq (n : ℕ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z - (τ : ℂ) / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z - (τ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) *
        ((-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
            π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)))) := by
  have hnum : cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z - (τ : ℂ) / 2) +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) *
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hden : cexp (2 * π * Complex.I * (z - (τ : ℂ) / 2)) *
      cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)) =
      cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hnum, hden]; ring

/-- Unconditional summability of the integer-index alternating series. -/
theorem summable_osp32_alt_int (n : ℕ) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) := by
  have hs := (summable_osp32_alt_half_shift n τ (z - (τ : ℂ) / 2)).mul_left
    (cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4))⁻¹
  refine hs.congr fun j ↦ ?_
  rw [osp32_alt_int_summand_eq, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

private lemma theta_sub_half_tau_of_add {τ : ℍ} {z a b : ℂ}
    (h : a = -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2)) *
      b) : b = Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * a := by
  have hmul := congrArg (Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * ·) h
  rw [show Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) *
      (-Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2)) * b) =
      (-Complex.I * Complex.I) * (cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) *
        cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2))) * b by ring,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Complex.exp_add,
    show (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) +
      (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2)) = 0 by ring,
    Complex.exp_zero, one_mul] at hmul
  exact hmul.symm

private lemma theta00_sub_half_tau (τ : ℍ) (z : ℂ) :
    τ.theta00 (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * τ.theta10 z := by
  have h := τ.theta10_add_half_tau (z - (τ : ℂ) / 2)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add,
    show (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) +
      (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2)) = 0 by ring,
    Complex.exp_zero, one_mul]

private lemma theta01_sub_half_tau (τ : ℍ) (z : ℂ) :
    τ.theta01 (z - (τ : ℂ) / 2) =
      Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * τ.theta11 z := by
  have h := τ.theta11_add_half_tau (z - (τ : ℂ) / 2)
  rw [sub_add_cancel] at h
  exact theta_sub_half_tau_of_add h

private lemma theta10_sub_half_tau (τ : ℍ) (z : ℂ) :
    τ.theta10 (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * τ.theta00 z := by
  have h := τ.theta00_add_half_tau (z - (τ : ℂ) / 2)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add,
    show (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) +
      (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z - (τ : ℂ) / 2)) = 0 by ring,
    Complex.exp_zero, one_mul]

private lemma theta11_sub_half_tau (τ : ℍ) (z : ℂ) :
    τ.theta11 (z - (τ : ℂ) / 2) =
      Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * τ.theta01 z := by
  have h := τ.theta01_add_half_tau (z - (τ : ℂ) / 2)
  rw [sub_add_cancel] at h
  exact theta_sub_half_tau_of_add h

/-- Integer-index alternating evaluation: for $n \in \mathbb{N}$, $\tau \in \mathbb{H}$, and
$z \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i j z} q^{j^2/2}}{1 - e^{2\pi i z} q^{j + n}} =
\frac{1}{2} q^{n^2/2} \left( -i (-1)^n \theta_{01}(\tau, 0) \frac{\theta_{10}(\tau, z)
\theta_{00}(\tau, z)}{\theta_{11}(\tau, z)} + \sum_{k=0}^{2n} (-1)^k q^{-(k - n)^2/2}
\theta_{01}(\tau, z) \right)$. -/
theorem tsum_osp32_alt_int (n : ℕ) (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)))) =
      1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * (-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta10 z * τ.theta00 z / τ.theta11 z) +
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
            τ.theta01 z) := by
  have hz' : (z - (τ : ℂ) / 2) + (τ : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rwa [sub_add_cancel]
  have h1 := tsum_osp32_alt_half_shift n τ hz'
  rw [theta00_sub_half_tau, theta01_sub_half_tau, theta10_sub_half_tau, theta11_sub_half_tau] at h1
  have hlhs : (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z - (τ : ℂ) / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z - (τ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) *
        ∑' j : ℤ, (-1 : ℂ) ^ j *
          cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ osp32_alt_int_summand_eq n τ z j
  rw [hlhs] at h1
  have hθ11 : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz
  apply mul_left_cancel₀ (Complex.exp_ne_zero (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4))
  rw [h1]
  field_simp [hθ11, Complex.I_ne_zero, Complex.exp_ne_zero _]
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  linear_combination ((-1 : ℂ) ^ n * τ.theta01 0 * τ.theta10 z * τ.theta00 z) * Complex.I_sq

private lemma osp32_pos_int_summand_eq (n : ℕ) (τ : ℍ) (z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) +
        π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 + cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) := by
  rw [show 2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) +
      π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) =
      π * Complex.I * (j : ℂ) +
      (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_int_mul_pi_I_eq, ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg,
    one_zpow, one_mul, cexp_two_pi_I_add_half, neg_mul, sub_neg_eq_add]

/-- Unconditional summability of the integer-index non-alternating series. -/
theorem summable_osp32_pos_int (n : ℕ) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) :=
  (summable_osp32_alt_int n τ (z + 1 / 2)).congr fun j ↦ osp32_pos_int_summand_eq n τ z j

/-- Integer-index non-alternating evaluation: for $n \in \mathbb{N}$, $\tau \in \mathbb{H}$, and
$z + 1/2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\sum_{j \in \mathbb{Z}} \frac{e^{2\pi i j z} q^{j^2/2}}{1 + e^{2\pi i z} q^{j + n}} =
\frac{1}{2} q^{n^2/2} \left( i (-1)^n \theta_{01}(\tau, 0) \frac{\theta_{11}(\tau, z)
\theta_{01}(\tau, z)}{\theta_{10}(\tau, z)} + \sum_{k=0}^{2n} (-1)^k q^{-(k - n)^2/2}
\theta_{00}(\tau, z) \right)$. -/
theorem tsum_osp32_pos_int (n : ℕ) (τ : ℍ) {z : ℂ}
    (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    (∑' j : ℤ,
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)))) =
      1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (Complex.I * (-1 : ℂ) ^ n * τ.theta01 0 * (τ.theta11 z * τ.theta01 z / τ.theta10 z) +
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ))) *
            τ.theta00 z) := by
  have h1 := tsum_osp32_alt_int n τ hz
  rw [theta00_add_half, theta01_add_half, theta10_add_half, theta11_add_half] at h1
  have hlhs : (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) +
        π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)))) =
      ∑' j : ℤ,
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 + cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) :=
    tsum_congr fun j ↦ osp32_pos_int_summand_eq n τ z j
  rw [← hlhs, h1]
  have hθ10 : τ.theta10 z ≠ 0 := mt (theta10_eq_zero_iff τ z).mp hz
  field_simp [hθ10]

/-! ### 5. Concrete Non-Vacuity Witness at $\tau = i$, $z = 1 / 3$ and $z = 0$ -/

/-- Concrete non-vacuity witness at $\tau = i$, $z = 1 / 3$ and $z = 0$, verifying that all
shifted points avoid the Gaussian period lattice $\mathbb{Z}i + \mathbb{Z}$, all four theta
evaluations are nonzero at $z = 1 / 3$, all four series identities hold at $z = 1 / 3$ for every
$n \in \mathbb{N}$, and the half-shifted alternating identity holds at $z = 0$ with a nonzero
value at $n = 0$. -/
theorem osp32_spec_I_nonvacuity :
    (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + 1 / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (0 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    UpperHalfPlane.I.theta01 0 ≠ 0 ∧
    UpperHalfPlane.I.theta00 (1 / 3) ≠ 0 ∧
    UpperHalfPlane.I.theta01 (1 / 3) ≠ 0 ∧
    UpperHalfPlane.I.theta10 (1 / 3) ≠ 0 ∧
    UpperHalfPlane.I.theta11 (1 / 3) ≠ 0 ∧
    (∀ n : ℕ,
      (∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (1 / 3) +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ)) /
        (1 - cexp (2 * π * Complex.I * (1 / 3)) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (UpperHalfPlane.I : ℂ)))) =
        1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) *
          ((-1 : ℂ) ^ n * UpperHalfPlane.I.theta01 0 *
              (UpperHalfPlane.I.theta00 (1 / 3) * UpperHalfPlane.I.theta10 (1 / 3) /
                UpperHalfPlane.I.theta01 (1 / 3)) -
            Complex.I * (∑ k ∈ Finset.range (2 * n + 1),
              (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 *
                (UpperHalfPlane.I : ℂ))) * UpperHalfPlane.I.theta11 (1 / 3)) ∧
      (∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (1 / 3) +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ)) /
        (1 + cexp (2 * π * Complex.I * (1 / 3)) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (UpperHalfPlane.I : ℂ)))) =
        1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) *
          (-Complex.I * (-1 : ℂ) ^ n * UpperHalfPlane.I.theta01 0 *
              (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta11 (1 / 3) /
                UpperHalfPlane.I.theta00 (1 / 3)) +
            (∑ k ∈ Finset.range (2 * n + 1),
              (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 *
                (UpperHalfPlane.I : ℂ))) * UpperHalfPlane.I.theta10 (1 / 3)) ∧
      (∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * (1 / 3) +
          π * Complex.I * (j : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) /
        (1 - cexp (2 * π * Complex.I * (1 / 3)) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (UpperHalfPlane.I : ℂ)))) =
        1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) *
          (-Complex.I * (-1 : ℂ) ^ n * UpperHalfPlane.I.theta01 0 *
              (UpperHalfPlane.I.theta10 (1 / 3) * UpperHalfPlane.I.theta00 (1 / 3) /
                UpperHalfPlane.I.theta11 (1 / 3)) +
            (∑ k ∈ Finset.range (2 * n + 1),
              (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 *
                (UpperHalfPlane.I : ℂ))) * UpperHalfPlane.I.theta01 (1 / 3)) ∧
      (∑' j : ℤ,
        cexp (2 * π * Complex.I * (j : ℂ) * (1 / 3) +
          π * Complex.I * (j : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) /
        (1 + cexp (2 * π * Complex.I * (1 / 3)) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (UpperHalfPlane.I : ℂ)))) =
        1 / 2 * cexp (π * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) *
          (Complex.I * (-1 : ℂ) ^ n * UpperHalfPlane.I.theta01 0 *
              (UpperHalfPlane.I.theta11 (1 / 3) * UpperHalfPlane.I.theta01 (1 / 3) /
                UpperHalfPlane.I.theta10 (1 / 3)) +
            (∑ k ∈ Finset.range (2 * n + 1),
              (-1 : ℂ) ^ k * cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 *
                (UpperHalfPlane.I : ℂ))) * UpperHalfPlane.I.theta00 (1 / 3))) ∧
    (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * 0 +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ)) /
      (1 - cexp (2 * π * Complex.I * 0) *
        cexp (2 * π * Complex.I * ((j : ℂ) + ((0 : ℕ) : ℂ) + 1 / 2) *
          (UpperHalfPlane.I : ℂ)))) =
      1 / 2 * (UpperHalfPlane.I.theta00 0 * UpperHalfPlane.I.theta10 0) ∧
    1 / 2 * (UpperHalfPlane.I.theta00 0 * UpperHalfPlane.I.theta10 0) ≠ 0 := by
  have hz0 : (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by
      push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 0 (by norm_num) (by norm_num)
  have hz1 : (1 / 3 : ℂ) + 1 / 2 ∉ UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) + 1 / 2 = ((5 / 6 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by
      push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice 0 (by norm_num) (by norm_num)
  have hz2 : (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 =
      ((1 / 3 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice (1 / 2) (by norm_num) (by norm_num)
  have hz3 : (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 ∉
      UpperHalfPlane.I.periodPair.lattice := by
    rw [show (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 =
      ((5 / 6 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) by push_cast; ring]
    exact ofReal_add_mul_I_notMem_I_lattice (1 / 2) (by norm_num) (by norm_num)
  have hz02 : (0 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice := by
    simpa using mt (theta01_eq_zero_iff UpperHalfPlane.I 0).mpr
      (theta01_zero_ne_zero UpperHalfPlane.I)
  have hθ00 : UpperHalfPlane.I.theta00 (1 / 3) ≠ 0 :=
    mt (theta00_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp hz3
  have hθ01 : UpperHalfPlane.I.theta01 (1 / 3) ≠ 0 :=
    mt (theta01_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp hz2
  have hθ10 : UpperHalfPlane.I.theta10 (1 / 3) ≠ 0 :=
    mt (theta10_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp hz1
  have hθ11 : UpperHalfPlane.I.theta11 (1 / 3) ≠ 0 :=
    mt (theta11_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp hz0
  have h00_0 : UpperHalfPlane.I.theta00 0 ≠ 0 := theta00_zero_ne_zero UpperHalfPlane.I
  have h01_0 : UpperHalfPlane.I.theta01 0 ≠ 0 := theta01_zero_ne_zero UpperHalfPlane.I
  have h10_0 : UpperHalfPlane.I.theta10 0 ≠ 0 := theta10_zero_ne_zero UpperHalfPlane.I
  have hzero := tsum_osp32_alt_half_shift 0 UpperHalfPlane.I hz02
  conv_rhs at hzero =>
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Complex.exp_zero, mul_one, pow_zero, one_mul, zero_mul, theta11_zero]
  rw [mul_div_assoc', mul_div_cancel_left₀ _ h01_0, sub_zero] at hzero
  exact ⟨hz0, hz1, hz2, hz3, hz02, h01_0, hθ00, hθ01, hθ10, hθ11,
    fun n ↦ ⟨tsum_osp32_alt_half_shift n UpperHalfPlane.I hz2,
      tsum_osp32_pos_half_shift n UpperHalfPlane.I hz3,
      tsum_osp32_alt_int n UpperHalfPlane.I hz0,
      tsum_osp32_pos_int n UpperHalfPlane.I hz1⟩,
    hzero, mul_ne_zero (by norm_num) (mul_ne_zero h00_0 h10_0)⟩

end Papers.arxiv_2305_08618

end
