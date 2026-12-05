module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.DenominatorIdentity

import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Half-Integer Specializations of $\Phi_1^{[1,0]}$ and $\widehat{\mathrm{sl}}(2|1)$ Sums

This module formalizes Section 2 of Minoru Wakimoto's paper *A note on Appell's functions related
to the denominators of affine Lie superalgebras $\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$*
(`arXiv:2305.08618`), expressing $\Phi_1^{[1,0]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ for
half-integer parameters $a = m / 2 \in \frac{1}{2}\mathbb{Z}_{\ge 0}$ and
$b = \ell / 2 \in \frac{1}{2}\mathbb{Z}$ in terms of Mumford's classical theta functions and
Kac–Wakimoto level-$1$ theta series, together with the eight half-integer specializations for
$\widehat{\mathrm{sl}}(2|1)$.

## Main declarations

- **Parametric half-integer reduction (`\eqref{App:eqn:2023-502b}`, `\eqref{App:eqn:2023-502c1}`,
  Lemma 2.1)**:
  `Papers.arxiv_2305_08618.summable_appellPhi1_spec_series`,
  `Papers.arxiv_2305_08618.hasSum_appellPhi1_spec_series`,
  `Papers.arxiv_2305_08618.appellPhi1_spec_series_eq`,
  `Papers.arxiv_2305_08618.appellPhiStar_one_zero_halfInt_shift_eq`,
  `Papers.arxiv_2305_08618.appellPhiStar_one_zero_zero_ne_kacWakimotoTheta`,
  `Papers.arxiv_2305_08618.appellPhi1_halfInt_shift_add_sub_eq`,
  `Papers.arxiv_2305_08618.tsum_appellPhi1_halfInt_shift_eq`.
- **Half-integer specializations (Lemma 2.2 `(i)–(iv)`)**:
  `Papers.arxiv_2305_08618.appellPhi1_one_zero_int_tau`,
  `Papers.arxiv_2305_08618.appellPhi1_one_zero_int_tau_add_half`,
  `Papers.arxiv_2305_08618.appellPhi1_one_zero_half_int_tau`,
  `Papers.arxiv_2305_08618.appellPhi1_one_zero_half_int_tau_add_half`.
- **Eight $\widehat{\mathrm{sl}}(2|1)$ theta-quotient formulas (Proposition 2.3 `1)(i)–(iv)`,
  `2)(i)–(iv)`)**:
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_pos_int`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_pos_half_shift`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_pos_half_tau`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_pos_half_shift_half_tau`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_alt_int`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_alt_half_shift`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_alt_half_tau`,
  `Papers.arxiv_2305_08618.two_mul_tsum_sl21_alt_half_shift_half_tau`.
- **Source discrepancy and concrete Gaussian non-vacuity witnesses**:
  `Papers.arxiv_2305_08618.eta_typo_508b_ne_theta00_I`,
  `Papers.arxiv_2305_08618.sl21_spec_I_nonvacuity`.

## Source correspondence

- `main.tex` (Section 2, lines 183–820):
  - `\eqref{App:eqn:2023-502b}`: `Papers.arxiv_2305_08618.appellPhi1_spec_series_eq`.
  - `\eqref{App:eqn:2023-502c1}`:
    `Papers.arxiv_2305_08618.appellPhiStar_one_zero_halfInt_shift_eq`.
  - `\label{App:lemma:2023-501a}` (`\eqref{App:eqn:2023-502a1}`, `\eqref{App:eqn:2023-502a2}`):
    `Papers.arxiv_2305_08618.appellPhi1_halfInt_shift_add_sub_eq`,
    `Papers.arxiv_2305_08618.tsum_appellPhi1_halfInt_shift_eq`.
  - `\label{App:lemma:2023-501b}` (`\eqref{App:eqn:2023-502d1}`–`\eqref{App:eqn:2023-502d4}`):
    `Papers.arxiv_2305_08618.appellPhi1_one_zero_int_tau`,
    `Papers.arxiv_2305_08618.appellPhi1_one_zero_int_tau_add_half`,
    `Papers.arxiv_2305_08618.appellPhi1_one_zero_half_int_tau`,
    `Papers.arxiv_2305_08618.appellPhi1_one_zero_half_int_tau_add_half`.
  - `\label{App:prop:2023-501a}` / `\label{cor:2023-414a}` (`\eqref{eqn:2023-425a1}`–
    `\eqref{eqn:2023-425a4}`, `\eqref{eqn:2023-425b1}`–`\eqref{eqn:2023-425b4}`):
    `Papers.arxiv_2305_08618.two_mul_tsum_sl21_pos_int` ..
    `Papers.arxiv_2305_08618.two_mul_tsum_sl21_alt_half_shift_half_tau`.

## Formalization Notes

- **Print discrepancy in `\eqref{App:eqn:2023-508b}` (line 592)**: the denominator of
  $\vartheta_{00}(\tau, 0)$ in the proof of Proposition 2.3 prints
  $\eta(\tau/2)^2 \eta(\tau)^2$ instead of $\eta(\tau/2)^2 \eta(2\tau)^2$ (witnessed at
  $\tau = i$ in `Papers.arxiv_2305_08618.eta_typo_508b_ne_theta00_I`; line 636 in the same proof
  uses the corrected factor $\eta(\tau)^2 \eta(4\tau)^2$ at $2\tau$).
-/

@[expose] public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ModularForm Real UpperHalfPlane

open UpperHalfPlane PaperLib.UpperHalfPlane

namespace UpperHalfPlane
export PaperLib.UpperHalfPlane (appellPhi appellPhi1 appellPhi2 appellPhiStar kacWakimotoTheta
  scalePos theta00 theta01 theta10 theta11)
end UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Parametric Series Formula and Half-Integer Reduction -/
private lemma exp_two_pi_I_half_int (ℓ : ℤ) :
    cexp (2 * π * Complex.I * ((ℓ : ℂ) / 2)) = (-1 : ℂ) ^ ℓ := by
  rw [show 2 * π * Complex.I * ((ℓ : ℂ) / 2) = (ℓ : ℂ) * (π * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
private lemma halfInt_sub_notMem_of_add_notMem {τ : ℍ} {z : ℂ} {m : ℕ} {ℓ : ℤ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice := by
  intro hmem
  apply hz
  rw [show z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 =
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) + (((m : ℤ) : ℂ) * (τ : ℂ) + (ℓ : ℂ)) by
      push_cast; ring]
  exact τ.periodPair.lattice.add_mem hmem (intCast_mul_add_intCast_mem_lattice_periodPair τ m ℓ)
private lemma appellPhi1_spec_term_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) (z : ℂ) (j : ℤ) :
    ((1 : ℂ) ^ j *
      (cexp (2 * π * Complex.I * (1 : ℝ) * (j : ℂ) *
          ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
            (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) +
        2 * π * Complex.I * (0 : ℝ) * (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((1 : ℝ) * (j : ℂ) ^ 2 + (0 : ℝ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (2 * π * Complex.I * (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))) =
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) := by
  simp only [one_zpow, one_mul, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Complex.exp_add]
  congr 1
  · congr 1; ring
  · congr 1
    rw [← exp_two_pi_I_half_int ℓ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring

/-- Unconditional summability of the specialized Appell–Lerch series for half-integer shifts
$a = m / 2$ ($m \in \mathbb{N}$) and $b = \ell / 2$ ($\ell \in \mathbb{Z}$). -/
theorem summable_appellPhi1_spec_series (τ : ℍ) (m : ℕ) (ℓ : ℤ) (z : ℂ) :
    Summable fun j : ℤ ↦
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) := by
  refine (summable_appellPhi1_term 1 one_pos 0 τ
    (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
    (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)).congr fun j ↦ ?_
  exact appellPhi1_spec_term_eq τ m ℓ z j

/-- Unconditional `HasSum` convergence of `UpperHalfPlane.appellPhi1` at
$(z_1, z_2) = (z + (m / 2)\tau + \ell / 2, z - (m / 2)\tau - \ell / 2)$. -/
theorem hasSum_appellPhi1_spec_series (τ : ℍ) (m : ℕ) (ℓ : ℤ) (z : ℂ) :
    HasSum (fun j : ℤ ↦
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))))
      (τ.appellPhi1 1 1 0
        (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0) := by
  refine (hasSum_appellPhi1 1 one_pos 0 τ
    (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
    (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0).congr_fun fun j ↦ ?_
  simp only [mul_zero, Complex.exp_zero, one_mul]
  exact (appellPhi1_spec_term_eq τ m ℓ z j).symm

/-- Series expansion (`\eqref{App:eqn:2023-502b}`) for `UpperHalfPlane.appellPhi1` at
$(z + (m / 2)\tau + \ell / 2, z - (m / 2)\tau - \ell / 2)$. -/
theorem appellPhi1_spec_series_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) (z : ℂ) :
    τ.appellPhi1 1 1 0
      (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      ∑' j : ℤ,
        cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) :=
  (hasSum_appellPhi1_spec_series τ m ℓ z).tsum_eq.symm
private lemma neg_one_zpow_two_mul_add_one (ℓ : ℤ) (m : ℕ) :
    ((-1 : ℂ) ^ ℓ) ^ (2 * m + 1) = (-1 : ℂ) ^ ℓ := by
  rw [← zpow_natCast, ← zpow_mul,
    show ℓ * ((2 * m + 1 : ℕ) : ℤ) = ℓ + 2 * (ℓ * (m : ℤ)) by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one]
private lemma appellPhiStar_sum_term_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) (z : ℂ) (k : ℕ) (j : ℤ) :
    ((-1 : ℂ) ^ (ℓ * (k : ℤ)) *
        cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ))) *
      cexp (2 * π * Complex.I * ((1 : ℝ) : ℂ) * ((j : ℂ) + ((k : ℝ) : ℂ) /
          (2 * ((1 : ℝ) : ℂ))) * (2 * z) +
        2 * π * Complex.I * ((1 : ℝ) : ℂ) * ((j : ℂ) + ((k : ℝ) : ℂ) /
          (2 * ((1 : ℝ) : ℂ))) ^ 2 * (τ : ℂ)) =
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) *
        ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ k := by
  have hpow : ((-1 : ℂ) ^ ℓ) ^ k = (-1 : ℂ) ^ (ℓ * (k : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hpow]
  simp only [Complex.ofReal_one, Complex.ofReal_natCast]
  rw [show (-1 : ℂ) ^ (ℓ * (k : ℤ)) * cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
      cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
      cexp (2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) * (2 * z) +
        2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) ^ 2 * (τ : ℂ)) =
      (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
        (cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
          cexp (2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) * (2 * z) +
            2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) ^ 2 * (τ : ℂ))) by ring,
    ← Complex.exp_add, ← Complex.exp_add]
  rw [show (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
      cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ) +
        (2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) * (2 * z) +
          2 * π * Complex.I * 1 * ((j : ℂ) + (k : ℂ) / (2 * 1)) ^ 2 * (τ : ℂ))) =
      (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
        cexp ((4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) +
          (k : ℂ) * (2 * π * Complex.I * z) +
          (k : ℂ) * (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) by
      congr 2; ring, Complex.exp_add, Complex.exp_add]
  ring
private lemma appellPhiStar_phi2_term_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) {z : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) (j : ℤ) :
    ((1 : ℂ) ^ (-j - (m : ℤ)) *
      (cexp (-2 * π * Complex.I * (1 : ℝ) * ((-j - (m : ℤ) : ℤ) : ℂ) *
          ((z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
            (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) -
        2 * π * Complex.I * (0 : ℝ) * (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((1 : ℝ) * ((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 +
          (0 : ℝ) * ((-j - (m : ℤ) : ℤ) : ℂ)) * (τ : ℂ))) /
      (1 - cexp (-2 * π * Complex.I * (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * (τ : ℂ)))) =
      -(cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) *
        ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) ^ (2 * m + 1) /
        (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) := by
  let w := (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))
  have hw_eq : w = cexp (2 * π * Complex.I * (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
    dsimp only [w]
    rw [← exp_two_pi_I_half_int ℓ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hw_ne : w ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero ℓ (by norm_num))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have h1w_ne : 1 - w ≠ 0 := by rw [hw_eq]; exact one_sub_exp_add_int_mul_ne_zero hz j
  have hsign_inv : ((-1 : ℂ) ^ ℓ)⁻¹ = cexp (π * Complex.I * (ℓ : ℂ)) := by
    rw [← inv_zpow, inv_neg, inv_one, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hden : 1 - cexp (-2 * π * Complex.I * (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) *
      cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * (τ : ℂ)) = 1 - w⁻¹ := by
    congr 1; dsimp only [w]
    rw [mul_inv, mul_inv, hsign_inv, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hnum : cexp (-2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) *
        (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 +
          (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) *
      cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ)) * w =
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) *
        w ^ (2 * m + 1) := by
    dsimp only [w]
    rw [mul_pow, mul_pow, neg_one_zpow_two_mul_add_one ℓ m, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul,
      show cexp (-2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) *
            (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 +
              (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) *
          cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ)) *
          ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) =
          (-1 : ℂ) ^ ℓ * cexp ((4 * π * Complex.I * (j : ℂ) * z +
              2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) +
            ((2 * m + 1 : ℕ) : ℂ) * (2 * π * Complex.I * z) +
            ((2 * m + 1 : ℕ) : ℂ) *
              (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) by
        rw [show cexp (-2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) *
              (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 +
                (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) *
            cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ)) *
            ((-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
              cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) =
            (-1 : ℂ) ^ ℓ * (cexp (-2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) *
                (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 +
                  (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) *
              cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ)) *
              cexp (2 * π * Complex.I * z) *
              cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))) by ring,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring, Complex.exp_add, Complex.exp_add]
    ring
  simp only [one_zpow, one_mul, mul_one, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
    add_zero]
  change _ / (1 - cexp (-2 * π * Complex.I * (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2)) *
      cexp (2 * π * Complex.I * ((-j - (m : ℤ) : ℤ) : ℂ) * (τ : ℂ))) =
    -(cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) *
      w ^ (2 * m + 1) / (1 - w))
  rw [hden, ← hnum, show 1 - w⁻¹ = -(1 - w) * w⁻¹ by
    rw [neg_mul, sub_mul, one_mul, mul_inv_cancel₀ hw_ne]; ring]
  have hden2 : -(1 - w) * w⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1w_ne) (inv_ne_zero hw_ne)
  field_simp [hw_ne, h1w_ne, hden2]; ring_nf

/-- Half-integer specialization (`\eqref{App:eqn:2023-502c1}`) for
`UpperHalfPlane.appellPhiStar` away from poles $z + (m/2)\tau + \ell/2 \in \mathbb{Z}\tau +
\mathbb{Z}$:
$\Phi^{[1,0]\ast}(\tau, z + \frac{m}{2}\tau + \frac{\ell}{2}, z - \frac{m}{2}\tau -
\frac{\ell}{2}, 0) = q^{(m/2)^2} \sum_{k=0}^{2m} (-1)^{\ell k} q^{-(k-m)^2/4}
\theta_{k,1}(\tau, 2z)$. -/
theorem appellPhiStar_one_zero_halfInt_shift_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) {z : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhiStar 1 1 0
      (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
          cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
          τ.kacWakimotoTheta (k : ℝ) 1 (2 * z) := by
  let z₁ := z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2
  let z₂ := z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2
  let w : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
    cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ))
  let A : ℤ → ℂ := fun j ↦
    cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
  have h1w_ne : ∀ j : ℤ, 1 - w j ≠ 0 := fun j ↦ by
    have hw_eq : w j =
        cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
      dsimp only [w, z₁]
      rw [← exp_two_pi_I_half_int ℓ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hw_eq]; exact one_sub_exp_add_int_mul_ne_zero hz j
  let e : ℤ ≃ ℤ :=
    ⟨fun j ↦ -j - m, fun j ↦ -j - m, fun j ↦ by dsimp only; omega, fun j ↦ by dsimp only; omega⟩
  have hs1 : Summable fun j : ℤ ↦ A j / (1 - w j) :=
    (summable_appellPhi1_spec_series τ m ℓ z).congr fun j ↦ by simp [A, w]
  have hs2 : Summable fun j : ℤ ↦ -(A j * w j ^ (2 * m + 1) / (1 - w j)) :=
    ((e.summable_iff).mpr (summable_appellPhi2_term 1 one_pos 0 τ z₁ z₂)).congr
      fun j ↦ appellPhiStar_phi2_term_eq τ m ℓ hz j
  have hphi2_eq : τ.appellPhi2 1 1 0 z₁ z₂ 0 =
      ∑' j : ℤ, -(A j * w j ^ (2 * m + 1) / (1 - w j)) := by
    rw [appellPhi2_def, mul_zero, Complex.exp_zero, one_mul, ← e.tsum_eq]
    exact tsum_congr fun j ↦ appellPhiStar_phi2_term_eq τ m ℓ hz j
  have hsum_add : τ.appellPhiStar 1 1 0 z₁ z₂ 0 =
      ∑' j : ℤ, ∑ k ∈ Finset.range (2 * m + 1), A j * w j ^ k := by
    rw [appellPhiStar_def, show τ.appellPhi1 1 1 0 z₁ z₂ 0 = ∑' j : ℤ, A j / (1 - w j) from
        (appellPhi1_spec_series_eq τ m ℓ z), hphi2_eq, ← hs1.tsum_add hs2]
    refine tsum_congr fun j ↦ ?_
    have h1 := h1w_ne j
    have hgeom : (1 - w j) * ∑ k ∈ Finset.range (2 * m + 1), w j ^ k = 1 - w j ^ (2 * m + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg (w j) (2 * m + 1)
    rw [← Finset.mul_sum]
    calc A j / (1 - w j) + -(A j * w j ^ (2 * m + 1) / (1 - w j))
        = A j * (1 - w j ^ (2 * m + 1)) / (1 - w j) := by ring
      _ = A j * ((1 - w j) * ∑ k ∈ Finset.range (2 * m + 1), w j ^ k) / (1 - w j) := by rw [hgeom]
      _ = A j * ∑ k ∈ Finset.range (2 * m + 1), w j ^ k := by field_simp [h1]
  have hhas : ∀ k ∈ Finset.range (2 * m + 1),
      HasSum (fun j : ℤ ↦ A j * w j ^ k)
        (cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          ((-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
            τ.kacWakimotoTheta (k : ℝ) 1 (2 * z))) := fun k _ ↦ by
    have hkw := (hasSum_kacWakimotoTheta (k : ℝ) one_pos τ (2 * z)).mul_left
      ((-1 : ℂ) ^ (ℓ * (k : ℤ)) *
        cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)))
    have heq : ((-1 : ℂ) ^ (ℓ * (k : ℤ)) *
          cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ))) *
          τ.kacWakimotoTheta (k : ℝ) 1 (2 * z) =
        cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          ((-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
            τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by ring
    rw [heq] at hkw
    exact hkw.congr_fun fun j ↦ (appellPhiStar_sum_term_eq τ m ℓ z k j).symm
  rw [hsum_add, (hasSum_sum hhas).tsum_eq, Finset.mul_sum]

/-- Sharpness witness for `Papers.arxiv_2305_08618.appellPhiStar_one_zero_halfInt_shift_eq`: at
$z = m = \ell = 0$, totalized division at $j = 0$ yields $\Phi^{[1,0]\ast}(\tau, 0, 0, 0) =
\theta_{0,1}(\tau, 0) - 1 \neq \theta_{0,1}(\tau, 0)$. -/
theorem appellPhiStar_one_zero_zero_ne_kacWakimotoTheta (τ : ℍ) :
    τ.appellPhiStar 1 1 0 0 0 0 ≠ τ.kacWakimotoTheta 0 1 0 := by
  have hs1 : Summable fun j : ℤ ↦ cexp (2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
    simpa using summable_appellPhi1_spec_series τ 0 0 0
  have hs2 : Summable fun j : ℤ ↦ cexp (2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (-2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
    ((Equiv.neg ℤ).summable_iff.mpr hs1).congr fun j ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, neg_sq]; congr 4; ring
  have hphi2 : τ.appellPhi2 1 1 0 0 0 0 =
      ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - cexp (-2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
    rw [appellPhi2_def, ← (Equiv.neg ℤ).tsum_eq]
    simp only [mul_zero, Complex.exp_zero, one_mul, one_zpow, add_zero, sub_zero,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Equiv.neg_apply, Int.cast_neg, neg_sq]
    exact tsum_congr fun j ↦ by congr 4; ring
  have hphi1 : τ.appellPhi1 1 1 0 0 0 0 =
      ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
    simpa using appellPhi1_spec_series_eq τ 0 0 0
  have hstar : τ.appellPhiStar 1 1 0 0 0 0 =
      ∑' j : ℤ, if j = 0 then (0 : ℂ) else cexp (2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) := by
    rw [appellPhiStar_def, hphi1, hphi2, ← hs1.tsum_add hs2]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j = 0
    · subst hj; simp
    · have hne : cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 1 := fun h1 ↦ by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have hlin : (j : ℂ) * (τ : ℂ) = (k : ℂ) := mul_left_cancel₀
          (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * π * Complex.I : ℂ) ≠ 0)
          (by rw [mul_assoc] at hk; rw [hk]; ring)
        have him : (j : ℝ) * τ.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hlin
        rcases mul_eq_zero.mp him with hj0 | hτ0
        · exact hj (by exact_mod_cast hj0)
        · exact τ.im_ne_zero hτ0
      have h1w : 1 - cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := sub_ne_zero.mpr hne.symm
      rw [show -2 * π * Complex.I * (j : ℂ) * (τ : ℂ) = -(2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
          by ring, Complex.exp_neg]
      simp only [hj, ↓reduceIte]
      have h1winv : 1 - (cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))⁻¹ ≠ 0 := fun h0 ↦
        hne (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
      field_simp [Complex.exp_ne_zero _, h1w, h1winv]; ring
  have hsub : τ.appellPhiStar 1 1 0 0 0 0 = τ.kacWakimotoTheta 0 1 0 - 1 := by
    rw [hstar, ← ((hasSum_kacWakimotoTheta 0 one_pos τ 0).sub (hasSum_ite_eq (0 : ℤ) 1)).tsum_eq]
    exact tsum_congr fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
  rw [hsub]; intro h0
  exact one_ne_zero (by linear_combination -h0 : (1 : ℂ) = 0)

/-- **Lemma 2.1, part 1 (`\eqref{App:eqn:2023-502a1}`)**: for $a = m / 2 \in
\frac{1}{2}\mathbb{Z}_{\ge 0}$, $b = \ell / 2 \in \frac{1}{2}\mathbb{Z}$, and
$z + a\tau + b \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi_1^{[1,0]}(\tau, z + a\tau + b, z - a\tau - b, 0)$ equals the $\widehat{\mathrm{sl}}(2|1)$
theta-quotient term plus the finite Kac–Wakimoto level-$1$ theta sum. -/
theorem appellPhi1_halfInt_shift_add_sub_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) {z : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 1 1 0
      (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      -Complex.I / 2 *
          (η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) /
            (τ.theta11 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) *
              τ.theta11 (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) +
        1 / 2 * cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
            τ.kacWakimotoTheta (k : ℝ) 1 (2 * z) := by
  have hz₂ := halfInt_sub_notMem_of_add_notMem hz
  have hdiff := appellPhi_one_zero_eq τ hz hz₂
  have hsum := appellPhiStar_one_zero_halfInt_shift_eq τ m ℓ hz
  rw [show (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) +
      (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) = 2 * z by ring] at hdiff
  rw [show τ.appellPhi1 1 1 0 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      1 / 2 * (τ.appellPhi 1 1 0 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
          (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 +
        τ.appellPhiStar 1 1 0 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
          (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0) by
      rw [appellPhi_def, appellPhiStar_def]; ring, hdiff, hsum]
  ring

/-- **Lemma 2.1, part 2 (`\eqref{App:eqn:2023-502a2}`)**: explicit series form of
`Papers.arxiv_2305_08618.appellPhi1_halfInt_shift_add_sub_eq`. -/
theorem tsum_appellPhi1_halfInt_shift_eq (τ : ℍ) (m : ℕ) (ℓ : ℤ) {z : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    (∑' j : ℤ,
      cexp (4 * π * Complex.I * (j : ℂ) * z + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - (-1 : ℂ) ^ ℓ * cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (m : ℂ) / 2) * (τ : ℂ)))) =
      -Complex.I / 2 *
          (η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) /
            (τ.theta11 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) *
              τ.theta11 (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2))) +
        1 / 2 * cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
          ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
            τ.kacWakimotoTheta (k : ℝ) 1 (2 * z) := by
  rw [← appellPhi1_spec_series_eq τ m ℓ z]
  exact appellPhi1_halfInt_shift_add_sub_eq τ m ℓ hz

/-! ### 2. Half-Integer Specializations (Lemma 2.2) -/

private lemma theta11_shift_pair_prod (τ : ℍ) (w : ℂ) (n r s : ℤ) :
    τ.theta11 (w + (n : ℂ) * (τ : ℂ)) *
        τ.theta11 (w + ((-n - r : ℤ) : ℂ) * (τ : ℂ) + ((-s : ℤ) : ℂ)) =
      (-1 : ℂ) ^ (r + s) *
        cexp (-π * Complex.I * ((n : ℂ) ^ 2 + ((n : ℂ) + (r : ℂ)) ^ 2) * (τ : ℂ) +
          2 * π * Complex.I * (r : ℂ) * w) * τ.theta11 w ^ 2 := by
  have h1 := theta11_add_int_mul_tau_add_int τ w n 0
  simp only [Int.cast_zero, add_zero] at h1
  have h2 := theta11_add_int_mul_tau_add_int τ w (-n - r) (-s)
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n - r + -s) = (-1 : ℂ) ^ (r + s) := by
    rw [← zpow_add₀ (by norm_num),
      show n + (-n - r + -s) = -(r + s) by ring, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [h1, h2]
  rw [show (-1 : ℂ) ^ n * cexp (-π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * (n : ℂ) * w) * τ.theta11 w *
      ((-1 : ℂ) ^ (-n - r + -s) * cexp (-π * Complex.I * ((-n - r : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * ((-n - r : ℤ) : ℂ) * w) * τ.theta11 w) =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n - r + -s)) *
        (cexp (-π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * (n : ℂ) * w) *
          cexp (-π * Complex.I * ((-n - r : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * ((-n - r : ℤ) : ℂ) * w)) * τ.theta11 w ^ 2 by ring,
    hsign, ← Complex.exp_add]
  congr 3; push_cast; ring

private lemma notMem_lattice_add_nat_tau {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice)
    (n : ℕ) : w + (n : ℂ) * (τ : ℂ) ∉ τ.periodPair.lattice := by
  intro hmem
  apply hw
  rw [show w = (w + (n : ℂ) * (τ : ℂ)) - (((n : ℤ) : ℂ) * (τ : ℂ) + (0 : ℤ)) by push_cast; ring]
  exact τ.periodPair.lattice.sub_mem hmem (intCast_mul_add_intCast_mem_lattice_periodPair τ n 0)

private lemma appellPhi1_one_zero_from_den (τ : ℍ) (m : ℕ) (ℓ : ℤ) {z θ : ℂ}
    (hz : z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2 ∉ τ.periodPair.lattice) (hθ : θ ^ 2 ≠ 0)
    (hden : τ.theta11 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2) *
        τ.theta11 (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) =
      (-1 : ℂ) ^ ℓ * cexp (-(2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ))) * θ ^ 2) :
    τ.appellPhi1 1 1 0 (z + (m : ℂ) / 2 * (τ : ℂ) + (ℓ : ℂ) / 2)
        (z - (m : ℂ) / 2 * (τ : ℂ) - (ℓ : ℂ) / 2) 0 =
      1 / 2 * cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)) *
        ((-1 : ℂ) ^ (ℓ + 1) * Complex.I * η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) / θ ^ 2 +
          ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (ℓ * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (m : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
              τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by
  have h := appellPhi1_halfInt_shift_add_sub_eq τ m ℓ hz
  have hpow : (-1 : ℂ) ^ (ℓ + 1) = -((-1 : ℂ) ^ ℓ) := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  rw [h, hden, hpow, Complex.exp_neg, mul_add (1 / 2 * cexp _)]
  congr 1
  have hsq2 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num), show ℓ + ℓ = 2 * ℓ by ring, zpow_mul, zpow_two]; simp
  have hden_ne : (-1 : ℂ) ^ ℓ * (cexp (2 * π * Complex.I * ((m : ℂ) / 2) ^ 2 * (τ : ℂ)))⁻¹ *
      θ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero ℓ (by norm_num))
      (inv_ne_zero (Complex.exp_ne_zero _))) hθ
  field_simp [hθ, Complex.exp_ne_zero _, hden_ne]
  rw [hsq2]; ring

/-- **Lemma 2.2 `(i)` (`\eqref{App:eqn:2023-502d1}`)**: for $n \in \mathbb{N}$ and
$z \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi_1^{[1,0]}(\tau, z + n\tau, z - n\tau, 0) = \frac{1}{2} q^{n^2}
\left\{ -i\,\frac{\eta(\tau)^3 \vartheta_{11}(\tau, 2z)}{\vartheta_{11}(\tau, z)^2} +
\sum_{k=0}^{4n} q^{-\frac{1}{4}(k - 2n)^2} \theta_{k, 1}(\tau, 2z) \right\}$. -/
theorem appellPhi1_one_zero_int_tau (τ : ℍ) (n : ℕ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.appellPhi1 1 1 0 (z + (n : ℂ) * (τ : ℂ)) (z - (n : ℂ) * (τ : ℂ)) 0 =
      1 / 2 * cexp (2 * π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) / τ.theta11 z ^ 2 +
          ∑ k ∈ Finset.range (4 * n + 1),
            cexp (2 * π * Complex.I * (-((k : ℂ) - 2 * (n : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
              τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by
  have hz' : z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rw [show z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 = z + (n : ℂ) * (τ : ℂ) by
      push_cast; ring]; exact notMem_lattice_add_nat_tau hz n
  have hden : τ.theta11 (z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2) *
      τ.theta11 (z - ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2) =
      (-1 : ℂ) ^ (0 : ℤ) * cexp (-(2 * π * Complex.I * (((2 * n : ℕ) : ℂ) / 2) ^ 2 * (τ : ℂ))) *
        τ.theta11 z ^ 2 := by
    have hp := theta11_shift_pair_prod τ z n 0 0; push_cast at hp ⊢
    simp only [add_zero, sub_zero, zero_div, zpow_zero, one_mul, zero_mul, mul_zero] at hp ⊢
    rw [show z + 2 * (n : ℂ) / 2 * (τ : ℂ) = z + (n : ℂ) * (τ : ℂ) by ring,
      show z - 2 * (n : ℂ) / 2 * (τ : ℂ) = z + -(n : ℂ) * (τ : ℂ) by ring,
      show (2 * (n : ℂ) / 2) = (n : ℂ) by ring, hp]
    congr 3; ring
  have h := appellPhi1_one_zero_from_den τ (2 * n) 0 hz'
    (pow_ne_zero 2 (mt (theta11_eq_zero_iff τ z).mp hz)) hden
  simpa [show 2 * (n : ℂ) / 2 = (n : ℂ) by ring, show 2 * (2 * n) + 1 = 4 * n + 1 by ring] using h

/-- **Lemma 2.2 `(ii)` (`\eqref{App:eqn:2023-502d2}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi_1^{[1,0]}(\tau, z + n\tau + \frac{1}{2}, z - n\tau - \frac{1}{2}, 0) = \frac{1}{2} q^{n^2}
\left\{ i\,\frac{\eta(\tau)^3 \vartheta_{11}(\tau, 2z)}{\vartheta_{10}(\tau, z)^2} +
\sum_{k=0}^{4n} (-1)^k q^{-\frac{1}{4}(k - 2n)^2} \theta_{k, 1}(\tau, 2z) \right\}$. -/
theorem appellPhi1_one_zero_int_tau_add_half (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 1 1 0 (z + (n : ℂ) * (τ : ℂ) + 1 / 2)
        (z - (n : ℂ) * (τ : ℂ) - 1 / 2) 0 =
      1 / 2 * cexp (2 * π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (Complex.I * η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) / τ.theta10 z ^ 2 +
          ∑ k ∈ Finset.range (4 * n + 1), (-1 : ℂ) ^ k *
            cexp (2 * π * Complex.I * (-((k : ℂ) - 2 * (n : ℂ)) ^ 2 / 4) * (τ : ℂ)) *
              τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by
  have hz' : z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rw [show z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2 =
      (z + 1 / 2) + (n : ℂ) * (τ : ℂ) by push_cast; ring]; exact notMem_lattice_add_nat_tau hz n
  have hden : τ.theta11 (z + ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2) *
      τ.theta11 (z - ((2 * n : ℕ) : ℂ) / 2 * (τ : ℂ) - ((1 : ℤ) : ℂ) / 2) =
      (-1 : ℂ) ^ (1 : ℤ) * cexp (-(2 * π * Complex.I * (((2 * n : ℕ) : ℂ) / 2) ^ 2 * (τ : ℂ))) *
        τ.theta10 z ^ 2 := by
    have hp := theta11_shift_pair_prod τ (z + 1 / 2) n 0 1; push_cast at hp ⊢
    rw [theta11_add_half, neg_sq] at hp
    simp only [zpow_one, zero_mul, mul_zero, add_zero, sub_zero] at hp ⊢
    rw [show z + 2 * (n : ℂ) / 2 * (τ : ℂ) + 1 / 2 = z + 1 / 2 + (n : ℂ) * (τ : ℂ) by ring,
      show z - 2 * (n : ℂ) / 2 * (τ : ℂ) - 1 / 2 = z + 1 / 2 + -(n : ℂ) * (τ : ℂ) + -1 by ring,
      show (2 * (n : ℂ) / 2) = (n : ℂ) by ring, hp]
    congr 3; ring
  have h := appellPhi1_one_zero_from_den τ (2 * n) 1 hz'
    (pow_ne_zero 2 (mt (theta10_eq_zero_iff τ z).mp hz)) hden
  simpa [show 2 * (n : ℂ) / 2 = (n : ℂ) by ring, show 2 * (2 * n) + 1 = 4 * n + 1 by ring] using h

/-- **Lemma 2.2 `(iii)` (`\eqref{App:eqn:2023-502d3}`)**: for $n \in \mathbb{N}$ and
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi_1^{[1,0]}(\tau, z + (n + \frac{1}{2})\tau, z - (n + \frac{1}{2})\tau, 0) =
\frac{1}{2} q^{(n + \frac{1}{2})^2}
\left\{ -i\,\frac{\eta(\tau)^3 \vartheta_{11}(\tau, 2z)}{\vartheta_{01}(\tau, z)^2} +
\sum_{k=0}^{4n+2} q^{-\frac{1}{4}(k - 2n - 1)^2} \theta_{k, 1}(\tau, 2z) \right\}$. -/
theorem appellPhi1_one_zero_half_int_tau (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 1 1 0 (z + ((n : ℂ) + 1 / 2) * (τ : ℂ))
        (z - ((n : ℂ) + 1 / 2) * (τ : ℂ)) 0 =
      1 / 2 * cexp (2 * π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (-Complex.I * η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) / τ.theta01 z ^ 2 +
          ∑ k ∈ Finset.range (4 * n + 3),
            cexp (2 * π * Complex.I * (-((k : ℂ) - 2 * (n : ℂ) - 1) ^ 2 / 4) * (τ : ℂ)) *
              τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by
  have hz' : z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 ∉
      τ.periodPair.lattice := by
    rw [show z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2 =
        (z + (τ : ℂ) / 2) + (n : ℂ) * (τ : ℂ) by push_cast; ring]
    exact notMem_lattice_add_nat_tau hz n
  have hden : τ.theta11 (z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((0 : ℤ) : ℂ) / 2) *
      τ.theta11 (z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((0 : ℤ) : ℂ) / 2) =
      (-1 : ℂ) ^ (0 : ℤ) *
        cexp (-(2 * π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) ^ 2 * (τ : ℂ))) *
        τ.theta01 z ^ 2 := by
    have hp := theta11_shift_pair_prod τ (z + (τ : ℂ) / 2) n 1 0; push_cast at hp ⊢
    rw [theta11_add_half_tau, mul_pow, mul_pow, show (-Complex.I) ^ 2 = -1 by
      rw [neg_sq, Complex.I_sq], ← Complex.exp_nat_mul] at hp
    simp only [zpow_one, neg_one_mul, zpow_zero, one_mul, add_zero, sub_zero, zero_div] at hp ⊢
    rw [show z + (2 * (n : ℂ) + 1) / 2 * (τ : ℂ) = z + (τ : ℂ) / 2 + (n : ℂ) * (τ : ℂ) by ring,
      show z - (2 * (n : ℂ) + 1) / 2 * (τ : ℂ) =
        z + (τ : ℂ) / 2 + (-(n : ℂ) - 1) * (τ : ℂ) by ring, hp,
      show -cexp (-π * Complex.I * ((n : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) * (τ : ℂ) +
        2 * π * Complex.I * 1 * (z + (τ : ℂ) / 2)) * (-cexp (((2 : ℕ) : ℂ) *
          (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z)) * τ.theta01 z ^ 2) =
        (cexp (-π * Complex.I * ((n : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) * (τ : ℂ) +
          2 * π * Complex.I * 1 * (z + (τ : ℂ) / 2)) * cexp (((2 : ℕ) : ℂ) *
          (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z))) * τ.theta01 z ^ 2 by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have h := appellPhi1_one_zero_from_den τ (2 * n + 1) 0 hz'
    (pow_ne_zero 2 (mt (theta01_eq_zero_iff τ z).mp hz)) hden
  simpa [show (2 * (n : ℂ) + 1) / 2 = (n : ℂ) + 1 / 2 by ring,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring,
    show ∀ k : ℂ, k - (2 * (n : ℂ) + 1) = k - 2 * (n : ℂ) - 1 by intro; ring] using h

/-- **Lemma 2.2 `(iv)` (`\eqref{App:eqn:2023-502d4}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$\Phi_1^{[1,0]}(\tau, z + (n + \frac{1}{2})\tau + \frac{1}{2},
z - (n + \frac{1}{2})\tau - \frac{1}{2}, 0) = \frac{1}{2} q^{(n + \frac{1}{2})^2}
\left\{ i\,\frac{\eta(\tau)^3 \vartheta_{11}(\tau, 2z)}{\vartheta_{00}(\tau, z)^2} +
\sum_{k=0}^{4n+2} (-1)^k q^{-\frac{1}{4}(k - 2n - 1)^2} \theta_{k, 1}(\tau, 2z) \right\}$. -/
theorem appellPhi1_one_zero_half_int_tau_add_half (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    τ.appellPhi1 1 1 0 (z + ((n : ℂ) + 1 / 2) * (τ : ℂ) + 1 / 2)
        (z - ((n : ℂ) + 1 / 2) * (τ : ℂ) - 1 / 2) 0 =
      1 / 2 * cexp (2 * π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (Complex.I * η (τ : ℂ) ^ 3 * τ.theta11 (2 * z) / τ.theta00 z ^ 2 +
          ∑ k ∈ Finset.range (4 * n + 3), (-1 : ℂ) ^ k *
            cexp (2 * π * Complex.I * (-((k : ℂ) - 2 * (n : ℂ) - 1) ^ 2 / 4) * (τ : ℂ)) *
              τ.kacWakimotoTheta (k : ℝ) 1 (2 * z)) := by
  have hz' : z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2 ∉
      τ.periodPair.lattice := by
    rw [show z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2 =
        (z + (1 + (τ : ℂ)) / 2) + (n : ℂ) * (τ : ℂ) by push_cast; ring]
    exact notMem_lattice_add_nat_tau hz n
  have hden : τ.theta11 (z + ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) / 2) *
      τ.theta11 (z - ((2 * n + 1 : ℕ) : ℂ) / 2 * (τ : ℂ) - ((1 : ℤ) : ℂ) / 2) =
      (-1 : ℂ) ^ (1 : ℤ) *
        cexp (-(2 * π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) / 2) ^ 2 * (τ : ℂ))) *
        τ.theta00 z ^ 2 := by
    have hp := theta11_shift_pair_prod τ (z + (1 + (τ : ℂ)) / 2) n 1 1; push_cast at hp ⊢
    rw [show z + (1 + (τ : ℂ)) / 2 = (z + (τ : ℂ) / 2) + 1 / 2 by ring,
      theta11_add_half, theta10_add_half_tau, neg_sq, mul_pow, ← Complex.exp_nat_mul] at hp
    simp only [zpow_two, neg_mul_neg, one_mul, zpow_one] at hp ⊢
    rw [show z + (2 * (n : ℂ) + 1) / 2 * (τ : ℂ) + 1 / 2 =
        z + (τ : ℂ) / 2 + 1 / 2 + (n : ℂ) * (τ : ℂ) by ring,
      show z - (2 * (n : ℂ) + 1) / 2 * (τ : ℂ) - 1 / 2 =
        z + (τ : ℂ) / 2 + 1 / 2 + (-(n : ℂ) - 1) * (τ : ℂ) + -1 by ring, hp,
      ← mul_assoc, ← Complex.exp_add,
      show -π * Complex.I * ((n : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) * (τ : ℂ) +
        2 * π * Complex.I * 1 * (z + (τ : ℂ) / 2 + 1 / 2) +
        ((2 : ℕ) : ℂ) * (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) =
        -(2 * π * Complex.I * ((2 * (n : ℂ) + 1) / 2) ^ 2 * (τ : ℂ)) + π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_one_mul]
  have h := appellPhi1_one_zero_from_den τ (2 * n + 1) 1 hz'
    (pow_ne_zero 2 (mt (theta00_eq_zero_iff τ z).mp hz)) hden
  simpa [show (2 * (n : ℂ) + 1) / 2 = (n : ℂ) + 1 / 2 by ring,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring,
    show ∀ k : ℂ, k - (2 * (n : ℂ) + 1) = k - 2 * (n : ℂ) - 1 by intro; ring] using h

/-! ### 3. Eight $\widehat{\mathrm{sl}}(2|1)$ Specializations (Proposition 2.3) -/

private lemma scalePos_half_two (τ : ℍ) :
    (τ.scalePos (1 / 2) (by norm_num)).scalePos 2 two_pos = τ := by
  rw [scalePos_scalePos]; ext; simp

private lemma half_notMem_scalePos_half {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice) :
    w / 2 ∉ (τ.scalePos (1 / 2) (by norm_num)).periodPair.lattice := fun hmem ↦ by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_scalePos, mul_one] at hab
  exact hw (PeriodPair.mem_lattice.mpr ⟨a, 2 * b, by
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
    have h2 := congrArg (2 * ·) hab; push_cast at h2 ⊢; linear_combination h2⟩)

private lemma add_one_div_two_notMem_scalePos_half {τ : ℍ} {w : ℂ}
    (hw : w ∉ τ.periodPair.lattice) :
    w / 2 + 1 / 2 ∉ (τ.scalePos (1 / 2) (by norm_num)).periodPair.lattice := fun hmem ↦ by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_scalePos, mul_one] at hab
  exact hw (PeriodPair.mem_lattice.mpr ⟨a, 2 * b - 1, by
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
    have h2 := congrArg (2 * ·) hab; push_cast at h2 ⊢; linear_combination h2⟩)

private lemma sum_range_add_neg_one_pow (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), (1 + (-1 : ℂ) ^ k) * f k =
      2 * ∑ r ∈ Finset.range (M + 1), f (2 * r) := by
  induction M with
  | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; ring
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (-1 : ℂ) ^ (2 * M + 1) = -1 by simp [pow_add],
      show (-1 : ℂ) ^ (2 * M + 1 + 1) = 1 by simp [pow_add]]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring]; ring

private lemma sum_range_sub_neg_one_pow (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), (1 - (-1 : ℂ) ^ k) * f k =
      2 * ∑ r ∈ Finset.range M, f (2 * r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, show (-1 : ℂ) ^ (2 * M + 1) = -1 by
      simp [pow_add], show (-1 : ℂ) ^ (2 * M + 1 + 1) = 1 by simp [pow_add]]
    ring

private lemma eta_cube_half_mul_theta11 (τ : ℍ) (z : ℂ) :
    η ((τ.scalePos (1 / 2) (by norm_num) : ℍ) : ℂ) ^ 3 *
        (τ.scalePos (1 / 2) (by norm_num)).theta11 z =
      τ.theta01 0 ^ 2 * τ.theta01 z * τ.theta11 z := by
  let τ' := τ.scalePos (1 / 2) (by norm_num)
  have h00 := theta00_mul_theta01_eq τ' (z / 2)
  have h11 := theta11_mul_theta10_eq τ' (z / 2)
  rw [scalePos_half_two, show 2 * (z / 2) = z by ring] at h00 h11
  change η (τ' : ℂ) ^ 3 * τ'.theta11 z = _
  rw [show z = 2 * (z / 2) by ring, theta11_two_mul_mul_eta_cube τ' (z / 2),
    show τ'.theta00 (z / 2) * τ'.theta01 (z / 2) * τ'.theta10 (z / 2) * τ'.theta11 (z / 2) =
      (τ'.theta00 (z / 2) * τ'.theta01 (z / 2)) * (τ'.theta11 (z / 2) * τ'.theta10 (z / 2)) by ring,
    h00, h11]
  ring_nf

private lemma theta_collapse_core {E A B D R1 R2 t0 hz : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (ht : t0 ≠ 0) (hzn : hz ≠ 0)
    (hE : E = t0 ^ 2 * D) (hsq : A ^ 2 * B ^ 2 = t0 ^ 2 * hz ^ 2)
    (hsub : B ^ 2 - A ^ 2 = R1) (hadd : B ^ 2 + A ^ 2 = R2) :
    (-Complex.I * E / A ^ 2 + Complex.I * E / B ^ 2 = -Complex.I * D * R1 / hz ^ 2) ∧
    (-Complex.I * E / A ^ 2 - Complex.I * E / B ^ 2 = -Complex.I * D * R2 / hz ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hl : -Complex.I * E / A ^ 2 + Complex.I * E / B ^ 2 =
        -Complex.I * E * (B ^ 2 - A ^ 2) / (A ^ 2 * B ^ 2) := by field_simp [hA, hB]; ring
    rw [hl, hE, hsub, hsq]; field_simp [ht, hzn]
  · have hl : -Complex.I * E / A ^ 2 - Complex.I * E / B ^ 2 =
        -Complex.I * E * (B ^ 2 + A ^ 2) / (A ^ 2 * B ^ 2) := by field_simp [hA, hB]; ring
    rw [hl, hE, hadd, hsq]; field_simp [ht, hzn]

private lemma theta_collapse_11_10 (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    (-Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta11 (z / 2) ^ 2 +
        Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta10 (z / 2) ^ 2 =
      2 * (-Complex.I * τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta11 z))) ∧
    (-Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta11 (z / 2) ^ 2 -
        Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta10 (z / 2) ^ 2 =
      2 * (-Complex.I * τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta11 z))) := by
  intro τ'
  have h11z : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz
  have h010 : τ.theta01 0 ≠ 0 := theta01_zero_ne_zero τ
  have hprod : τ'.theta11 (z / 2) * τ'.theta10 (z / 2) = τ.theta01 0 * τ.theta11 z := by
    have h := theta11_mul_theta10_eq τ' (z / 2)
    rwa [scalePos_half_two, show 2 * (z / 2) = z by ring] at h
  have hsub := theta10_sq_sub_theta11_sq_eq τ' (z / 2)
  have hadd := theta10_sq_add_theta11_sq_eq τ' (z / 2)
  rw [scalePos_half_two, show 2 * (z / 2) = z by ring] at hsub hadd
  have hsq : τ'.theta11 (z / 2) ^ 2 * τ'.theta10 (z / 2) ^ 2 =
      τ.theta01 0 ^ 2 * τ.theta11 z ^ 2 := by
    linear_combination (τ'.theta11 (z / 2) * τ'.theta10 (z / 2) + τ.theta01 0 * τ.theta11 z) * hprod
  have heta : η (τ' : ℂ) ^ 3 * τ'.theta11 z =
      τ.theta01 0 ^ 2 * (τ.theta01 z * τ.theta11 z) := by
    rw [eta_cube_half_mul_theta11 τ z]; ring
  have hcore := theta_collapse_core (left_ne_zero_of_mul (hprod ▸ mul_ne_zero h010 h11z))
    (right_ne_zero_of_mul (hprod ▸ mul_ne_zero h010 h11z)) h010 h11z heta hsq hsub hadd
  refine ⟨?_, ?_⟩
  · simp_rw [mul_assoc (-Complex.I) (η (τ' : ℂ) ^ 3), mul_assoc Complex.I (η (τ' : ℂ) ^ 3)]
    rw [hcore.1]; field_simp [h11z]
  · simp_rw [mul_assoc (-Complex.I) (η (τ' : ℂ) ^ 3), mul_assoc Complex.I (η (τ' : ℂ) ^ 3)]
    rw [hcore.2]; field_simp [h11z]

private lemma theta_collapse_01_00 (τ : ℍ) {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    (-Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta01 (z / 2) ^ 2 +
        Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta00 (z / 2) ^ 2 =
      2 * (-Complex.I * τ.theta10 0 * (τ.theta10 z * τ.theta11 z / τ.theta01 z))) ∧
    (-Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta01 (z / 2) ^ 2 -
        Complex.I * η (τ' : ℂ) ^ 3 * τ'.theta11 z / τ'.theta00 (z / 2) ^ 2 =
      2 * (-Complex.I * τ.theta00 0 * (τ.theta00 z * τ.theta11 z / τ.theta01 z))) := by
  intro τ'
  have h01z : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
  have h010 : τ.theta01 0 ≠ 0 := theta01_zero_ne_zero τ
  have hprod : τ'.theta00 (z / 2) * τ'.theta01 (z / 2) = τ.theta01 0 * τ.theta01 z := by
    have h := theta00_mul_theta01_eq τ' (z / 2)
    rwa [scalePos_half_two, show 2 * (z / 2) = z by ring] at h
  have hsub := theta00_sq_sub_theta01_sq_eq τ' (z / 2)
  have hadd := theta00_sq_add_theta01_sq_eq τ' (z / 2)
  rw [scalePos_half_two, show 2 * (z / 2) = z by ring] at hsub hadd
  have hsq : τ'.theta01 (z / 2) ^ 2 * τ'.theta00 (z / 2) ^ 2 =
      τ.theta01 0 ^ 2 * τ.theta01 z ^ 2 := by
    linear_combination (τ'.theta00 (z / 2) * τ'.theta01 (z / 2) + τ.theta01 0 * τ.theta01 z) * hprod
  have heta : η (τ' : ℂ) ^ 3 * τ'.theta11 z =
      τ.theta01 0 ^ 2 * (τ.theta01 z * τ.theta11 z) := by
    rw [eta_cube_half_mul_theta11 τ z]; ring
  have hcore := theta_collapse_core (right_ne_zero_of_mul (hprod ▸ mul_ne_zero h010 h01z))
    (left_ne_zero_of_mul (hprod ▸ mul_ne_zero h010 h01z)) h010 h01z heta hsq hsub hadd
  refine ⟨?_, ?_⟩
  · simp_rw [mul_assoc (-Complex.I) (η (τ' : ℂ) ^ 3), mul_assoc Complex.I (η (τ' : ℂ) ^ 3)]
    rw [hcore.1]; field_simp [h01z]
  · simp_rw [mul_assoc (-Complex.I) (η (τ' : ℂ) ^ 3), mul_assoc Complex.I (η (τ' : ℂ) ^ 3)]
    rw [hcore.2]; field_simp [h01z]

private lemma appellPhi1_half_tau_pair (τ : ℍ) (a z : ℂ)
    (hz1 : z / 2 + a * (τ.scalePos (1 / 2) (by norm_num) : ℂ) ∉
      (τ.scalePos (1 / 2) (by norm_num)).periodPair.lattice)
    (hz2 : z / 2 + a * (τ.scalePos (1 / 2) (by norm_num) : ℂ) + 1 / 2 ∉
      (τ.scalePos (1 / 2) (by norm_num)).periodPair.lattice) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    (τ'.appellPhi1 1 1 0 (z / 2 + a * (τ' : ℂ)) (z / 2 - a * (τ' : ℂ)) 0 +
      τ'.appellPhi1 1 1 0 (z / 2 + a * (τ' : ℂ) + 1 / 2)
        (z / 2 - a * (τ' : ℂ) - 1 / 2) 0 =
      2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + a) * (τ : ℂ)))) ∧
    (τ'.appellPhi1 1 1 0 (z / 2 + a * (τ' : ℂ)) (z / 2 - a * (τ' : ℂ)) 0 -
      τ'.appellPhi1 1 1 0 (z / 2 + a * (τ' : ℂ) + 1 / 2)
        (z / 2 - a * (τ' : ℂ) - 1 / 2) 0 =
      2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + a) * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + a) * (τ : ℂ)))) ∧
    Summable fun j : ℤ ↦
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + a) * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + a) * (τ : ℂ))) := by
  intro τ'
  have hs1 := summable_appellPhi1_term 1 one_pos 0 τ'
    (z / 2 + a * (τ' : ℂ)) (z / 2 - a * (τ' : ℂ))
  have hs2 := summable_appellPhi1_term 1 one_pos 0 τ'
    (z / 2 + a * (τ' : ℂ) + 1 / 2) (z / 2 - a * (τ' : ℂ) - 1 / 2)
  let A : ℤ → ℂ := fun j ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
  let x : ℤ → ℂ := fun j ↦
    cexp (2 * π * Complex.I * (z / 2 + a * (τ' : ℂ))) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ))
  have ht1 : ∀ j : ℤ, (1 : ℂ) ^ j * (cexp (2 * π * Complex.I * (1 : ℝ) * (j : ℂ) *
        ((z / 2 + a * (τ' : ℂ)) + (z / 2 - a * (τ' : ℂ))) +
        2 * π * Complex.I * (0 : ℝ) * (z / 2 + a * (τ' : ℂ))) *
        cexp (2 * π * Complex.I * ((1 : ℝ) * (j : ℂ) ^ 2 + (0 : ℝ) * (j : ℂ)) * (τ' : ℂ))) /
      (1 - cexp (2 * π * Complex.I * (z / 2 + a * (τ' : ℂ))) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ))) = A j / (1 - x j) := fun j ↦ by
    simp only [one_zpow, one_mul, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, A, x]
    congr 1; rw [← Complex.exp_add]; congr 1; simp only [τ', coe_scalePos]; push_cast; ring
  have hden2 : ∀ j : ℤ, 1 - cexp (2 * π * Complex.I * (z / 2 + a * (τ' : ℂ) + 1 / 2)) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ)) = 1 + x j := fun j ↦ by
    dsimp only [x]
    rw [show 2 * π * Complex.I * (z / 2 + a * (τ' : ℂ) + 1 / 2) =
        2 * π * Complex.I * (z / 2 + a * (τ' : ℂ)) + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_mul, sub_neg_eq_add]
  have ht2 : ∀ j : ℤ, (1 : ℂ) ^ j * (cexp (2 * π * Complex.I * (1 : ℝ) * (j : ℂ) *
        ((z / 2 + a * (τ' : ℂ) + 1 / 2) + (z / 2 - a * (τ' : ℂ) - 1 / 2)) +
        2 * π * Complex.I * (0 : ℝ) * (z / 2 + a * (τ' : ℂ) + 1 / 2)) *
        cexp (2 * π * Complex.I * ((1 : ℝ) * (j : ℂ) ^ 2 + (0 : ℝ) * (j : ℂ)) * (τ' : ℂ))) /
      (1 - cexp (2 * π * Complex.I * (z / 2 + a * (τ' : ℂ) + 1 / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ))) = A j / (1 + x j) := fun j ↦ by
    rw [hden2 j]
    simp only [one_zpow, one_mul, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, A]
    congr 1; rw [← Complex.exp_add]; congr 1; simp only [τ', coe_scalePos]; push_cast; ring
  have hx1 : ∀ j : ℤ, 1 - x j ≠ 0 := one_sub_exp_add_int_mul_ne_zero hz1
  have hx2 : ∀ j : ℤ, 1 + x j ≠ 0 := fun j ↦ by
    have h' := one_sub_exp_add_int_mul_ne_zero hz2 j; simpa only [← hden2 j] using h'
  have hxsq : ∀ j : ℤ, x j ^ 2 = cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + a) * (τ : ℂ)) := fun j ↦ by
    dsimp only [x]; rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [τ', coe_scalePos]; push_cast; ring
  have hsub_term : ∀ j : ℤ, A j / (1 - x j) - A j / (1 + x j) =
      2 * (cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + a) * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + a) * (τ : ℂ)))) := fun j ↦ by
    have hsq_ne : 1 - x j ^ 2 ≠ 0 := by
      rw [show 1 - x j ^ 2 = (1 - x j) * (1 + x j) by ring]; exact mul_ne_zero (hx1 j) (hx2 j)
    rw [show A j / (1 - x j) - A j / (1 + x j) = 2 * (A j * x j / (1 - x j ^ 2)) by
      field_simp [hx1 j, hx2 j, hsq_ne]; ring, hxsq j]
    congr 2; dsimp only [A, x]; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [τ', coe_scalePos]; push_cast; ring
  refine ⟨?_, ?_, ((hs1.sub hs2).mul_left (1 / 2 : ℂ)).congr fun j ↦ by
    rw [ht1 j, ht2 j, hsub_term j]; ring⟩
  · rw [appellPhi1_def, appellPhi1_def]
    simp only [mul_zero, Complex.exp_zero, one_mul]
    rw [← hs1.tsum_add hs2, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hsq_ne : 1 - x j ^ 2 ≠ 0 := by
      rw [show 1 - x j ^ 2 = (1 - x j) * (1 + x j) by ring]; exact mul_ne_zero (hx1 j) (hx2 j)
    rw [ht1 j, ht2 j, show A j / (1 - x j) + A j / (1 + x j) = 2 * A j / (1 - x j ^ 2) by
      field_simp [hx1 j, hx2 j, hsq_ne]; ring, hxsq j, mul_div_assoc]
  · rw [appellPhi1_def, appellPhi1_def]
    simp only [mul_zero, Complex.exp_zero, one_mul]
    rw [← hs1.tsum_sub hs2, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [ht1 j, ht2 j, hsub_term j]

private lemma sum_kacWakimotoTheta_even_parity (τ : ℍ) (M : ℕ) (c z : ℂ) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    (∑ k ∈ Finset.range (2 * M + 1),
        cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) +
      (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ k *
        cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) =
    2 * ∑ r ∈ Finset.range (M + 1),
      cexp (-π * Complex.I * ((r : ℂ) - c / 2) ^ 2 * (τ : ℂ)) * τ.theta00 z := by
  intro τ'
  rw [← Finset.sum_add_distrib]
  have hcongr : ∑ k ∈ Finset.range (2 * M + 1),
        (cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
            τ'.kacWakimotoTheta (k : ℝ) 1 z +
          (-1 : ℂ) ^ k *
            cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
              τ'.kacWakimotoTheta (k : ℝ) 1 z) =
      ∑ k ∈ Finset.range (2 * M + 1), (1 + (-1 : ℂ) ^ k) *
        (cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, sum_range_add_neg_one_pow]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hθ := kacWakimotoTheta_even_one r τ' (z / 2)
  push_cast at hθ
  rw [scalePos_half_two, show 2 * (z / 2) = z by ring] at hθ
  rw [show (((2 * r : ℕ) : ℝ)) = 2 * (r : ℝ) by push_cast; ring, hθ]
  congr 2; simp only [τ', coe_scalePos]; push_cast; ring

private lemma sum_kacWakimotoTheta_odd_parity (τ : ℍ) (M : ℕ) (c z : ℂ) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    (∑ k ∈ Finset.range (2 * M + 1),
        cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) -
      (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ k *
        cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) =
    2 * ∑ r ∈ Finset.range M,
      cexp (-π * Complex.I * ((r : ℂ) + 1 / 2 - c / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z := by
  intro τ'
  rw [← Finset.sum_sub_distrib]
  have hcongr : ∑ k ∈ Finset.range (2 * M + 1),
        (cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
            τ'.kacWakimotoTheta (k : ℝ) 1 z -
          (-1 : ℂ) ^ k *
            cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
              τ'.kacWakimotoTheta (k : ℝ) 1 z) =
      ∑ k ∈ Finset.range (2 * M + 1), (1 - (-1 : ℂ) ^ k) *
        (cexp (2 * π * Complex.I * (-((k : ℂ) - c) ^ 2 / 4) * (τ' : ℂ)) *
          τ'.kacWakimotoTheta (k : ℝ) 1 z) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, sum_range_sub_neg_one_pow]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hθ := kacWakimotoTheta_odd_one r τ' (z / 2)
  push_cast at hθ
  rw [scalePos_half_two, show 2 * (z / 2) = z by ring] at hθ
  rw [show (((2 * r + 1 : ℕ) : ℝ)) = 2 * (r : ℝ) + 1 by push_cast; ring, hθ]
  congr 2; simp only [τ', coe_scalePos]; push_cast; ring

private lemma half_mul_add_half_mul {Q T1 T2 S1 S2 T S : ℂ}
    (hT : T1 + T2 = 2 * T) (hS : S1 + S2 = 2 * S) :
    1 / 2 * Q * (T1 + S1) + 1 / 2 * Q * (T2 + S2) = Q * (T + S) := by
  linear_combination 1 / 2 * Q * hT + 1 / 2 * Q * hS

private lemma half_mul_sub_half_mul {Q T1 T2 S1 S2 T S : ℂ}
    (hT : T1 - T2 = 2 * T) (hS : S1 - S2 = 2 * S) :
    1 / 2 * Q * (T1 + S1) - 1 / 2 * Q * (T2 + S2) = Q * (T + S) := by
  linear_combination 1 / 2 * Q * hT + 1 / 2 * Q * hS

private lemma halfInt_even_notMem_pair {τ : ℍ} {z : ℂ} (hz : z ∉ τ.periodPair.lattice)
    (n : ℕ) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    z / 2 ∉ τ'.periodPair.lattice ∧ z / 2 + 1 / 2 ∉ τ'.periodPair.lattice ∧
    z / 2 + (n : ℂ) * (τ' : ℂ) ∉ τ'.periodPair.lattice ∧
    z / 2 + (n : ℂ) * (τ' : ℂ) + 1 / 2 ∉ τ'.periodPair.lattice := by
  intro τ'
  have hz1 : z / 2 ∉ τ'.periodPair.lattice := half_notMem_scalePos_half hz
  have hz2 : z / 2 + 1 / 2 ∉ τ'.periodPair.lattice := add_one_div_two_notMem_scalePos_half hz
  refine ⟨hz1, hz2, notMem_lattice_add_nat_tau hz1 n, ?_⟩
  rw [show z / 2 + (n : ℂ) * (τ' : ℂ) + 1 / 2 = (z / 2 + 1 / 2) + (n : ℂ) * (τ' : ℂ) by ring]
  exact notMem_lattice_add_nat_tau hz2 n

private lemma halfInt_odd_notMem_pair {τ : ℍ} {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) (n : ℕ) :
    let τ' := τ.scalePos (1 / 2) (by norm_num)
    z / 2 + (τ' : ℂ) / 2 ∉ τ'.periodPair.lattice ∧
    z / 2 + (1 + (τ' : ℂ)) / 2 ∉ τ'.periodPair.lattice ∧
    z / 2 + ((n : ℂ) + 1 / 2) * (τ' : ℂ) ∉ τ'.periodPair.lattice ∧
    z / 2 + ((n : ℂ) + 1 / 2) * (τ' : ℂ) + 1 / 2 ∉ τ'.periodPair.lattice := by
  intro τ'
  have hz1 : z / 2 + (τ' : ℂ) / 2 ∉ τ'.periodPair.lattice := by
    have h := half_notMem_scalePos_half (w := z + (τ : ℂ) / 2) hz
    rwa [show (z + (τ : ℂ) / 2) / 2 = z / 2 + (τ' : ℂ) / 2 by
      simp only [τ', coe_scalePos]; push_cast; ring] at h
  have hz2 : z / 2 + (1 + (τ' : ℂ)) / 2 ∉ τ'.periodPair.lattice := by
    have h := add_one_div_two_notMem_scalePos_half (w := z + (τ : ℂ) / 2) hz
    rwa [show (z + (τ : ℂ) / 2) / 2 + 1 / 2 = z / 2 + (1 + (τ' : ℂ)) / 2 by
      simp only [τ', coe_scalePos]; push_cast; ring] at h
  refine ⟨hz1, hz2, ?_, ?_⟩
  · rw [show z / 2 + ((n : ℂ) + 1 / 2) * (τ' : ℂ) =
        (z / 2 + (τ' : ℂ) / 2) + (n : ℂ) * (τ' : ℂ) by ring]
    exact notMem_lattice_add_nat_tau hz1 n
  · rw [show z / 2 + ((n : ℂ) + 1 / 2) * (τ' : ℂ) + 1 / 2 =
        (z / 2 + (1 + (τ' : ℂ)) / 2) + (n : ℂ) * (τ' : ℂ) by ring]
    exact notMem_lattice_add_nat_tau hz2 n

private lemma two_mul_tsum_sl21_pos_int_sub_aux (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    (2 * ∑' j : ℤ,
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + (n : ℂ)) * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta11 z) +
          ∑ r ∈ Finset.range (2 * n),
            cexp (-π * Complex.I * ((r : ℂ) - (n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
              τ.theta10 z)) ∧
    Summable fun j : ℤ ↦
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + (n : ℂ)) * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) := by
  let τ' := τ.scalePos (1 / 2) (by norm_num)
  obtain ⟨hz1, hz2, hz1n, hz2n⟩ := halfInt_even_notMem_pair hz n
  obtain ⟨_, hsub_sum, hsumm⟩ := appellPhi1_half_tau_pair τ (n : ℂ) z hz1n hz2n
  refine ⟨?_, hsumm⟩
  have h1 := appellPhi1_one_zero_int_tau τ' n hz1
  have h2 := appellPhi1_one_zero_int_tau_add_half τ' n hz2
  have hsum := sum_kacWakimotoTheta_odd_parity τ (2 * n) (2 * (n : ℂ)) z
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by ring] at hsum
  simp_rw [show ∀ r : ℕ, (r : ℂ) + 1 / 2 - 2 * (n : ℂ) / 2 = (r : ℂ) - (n : ℂ) + 1 / 2 by
    intro; ring] at hsum
  rw [← hsub_sum, h1, h2, show 2 * (z / 2) = z by ring,
    show cexp (2 * π * Complex.I * (n : ℂ) ^ 2 * (τ' : ℂ)) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) by
      congr 1; simp only [τ', coe_scalePos]; push_cast; ring]
  exact half_mul_sub_half_mul (theta_collapse_11_10 τ hz).2 hsum

/-- **Proposition 2.3 `1)(i)` (`\eqref{eqn:2023-425a1}`)**: for $n \in \mathbb{N}$ and
$z \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} \frac{e^{2\pi i j z} q^{\frac{1}{2} j^2}}{1 - e^{2\pi i z} q^{j + n}} =
q^{\frac{1}{2} n^2} \left\{ -i\,\vartheta_{00}(\tau, 0)
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{11}(\tau, z)} +
\sum_{k=0}^{2n} q^{-\frac{1}{2}(k - n)^2} \vartheta_{00}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_pos_int (τ : ℍ) (n : ℕ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta11 z) +
          ∑ k ∈ Finset.range (2 * n + 1),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ)) * τ.theta00 z) := by
  let τ' := τ.scalePos (1 / 2) (by norm_num)
  obtain ⟨hz1, hz2, hz1n, hz2n⟩ := halfInt_even_notMem_pair hz n
  obtain ⟨hadd_sum, _, _⟩ := appellPhi1_half_tau_pair τ (n : ℂ) z hz1n hz2n
  have h1 := appellPhi1_one_zero_int_tau τ' n hz1
  have h2 := appellPhi1_one_zero_int_tau_add_half τ' n hz2
  have hsum := sum_kacWakimotoTheta_even_parity τ (2 * n) (2 * (n : ℂ)) z
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by ring, show 2 * (n : ℂ) / 2 = (n : ℂ) by ring] at hsum
  rw [← hadd_sum, h1, h2, show 2 * (z / 2) = z by ring,
    show cexp (2 * π * Complex.I * (n : ℂ) ^ 2 * (τ' : ℂ)) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) by
      congr 1; simp only [τ', coe_scalePos]; push_cast; ring]
  exact half_mul_add_half_mul (theta_collapse_11_10 τ hz).1 hsum

/-- **Proposition 2.3 `1)(ii)` (`\eqref{eqn:2023-425a2}`)**: for $n \in \mathbb{N}$ and
$z \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} \frac{e^{2\pi i (j - \frac{1}{2}) z} q^{\frac{1}{2}(j - \frac{1}{2})^2}}
{1 - e^{2\pi i z} q^{j + n}} = q^{\frac{1}{2}(n + \frac{1}{2})^2}
\left\{ -i\,\vartheta_{10}(\tau, 0)
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{00}(\tau, z)}{\vartheta_{11}(\tau, z)} +
\sum_{k=0}^{2n+1} q^{-\frac{1}{2}(k - n - \frac{1}{2})^2} \vartheta_{10}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_pos_half_shift (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
            π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (-Complex.I * τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta11 z) +
          ∑ k ∈ Finset.range (2 * n + 2),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) *
              τ.theta10 z) := by
  obtain ⟨hsub_eq, hsub_summable⟩ := two_mul_tsum_sl21_pos_int_sub_aux τ n hz
  have hθ_sum : Summable fun j : ℤ ↦ cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) :=
    ((Equiv.addRight (-1 : ℤ)).summable_iff.mpr (hasSum_theta10 τ z).summable).congr fun j ↦ by
      simp only [Function.comp_def, Equiv.coe_addRight]; congr 1; push_cast; ring
  have hθ_tsum : ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) = τ.theta10 z := by
    rw [← (hasSum_theta10 τ z).tsum_eq]
    conv_rhs => rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    exact tsum_congr fun j ↦ by simp only [Equiv.coe_addRight]; congr 1; push_cast; ring
  have hsplit : (∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ)))) =
      τ.theta10 z + cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
        ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + (n : ℂ)) * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) := by
    rw [← hθ_tsum, ← tsum_mul_left,
      ← hθ_sum.tsum_add (hsub_summable.mul_left
        (cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ))))]
    refine tsum_congr fun j ↦ ?_
    set D := 1 - cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))
    have hden_ne : D ≠ 0 := by
      have h' := one_sub_exp_add_int_mul_ne_zero hz (j + n)
      rwa [show ((j + n : ℤ) : ℂ) = (j : ℂ) + (n : ℂ) by push_cast; ring] at h'
    set U := cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ))
    set V := cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + (n : ℂ)) * (τ : ℂ))
    have hmul : U * (cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) = V := by
      dsimp only [U, V]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hUV : U / D = U + V / D := by rw [← hmul]; field_simp [hden_ne]; ring
    simpa only [V, mul_div_assoc] using hUV
  rw [hsplit, mul_add, mul_left_comm 2 (cexp _), hsub_eq]
  have hq : cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsum_bd : 2 * τ.theta10 z +
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        ∑ r ∈ Finset.range (2 * n),
          cexp (-π * Complex.I * ((r : ℂ) - (n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        ∑ k ∈ Finset.range (2 * n + 2),
          cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z := by
    rw [show 2 * n + 2 = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
      mul_add, mul_add, show cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (cexp (-π * Complex.I * (((0 : ℕ) : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z) =
        τ.theta10 z by rw [← mul_assoc, ← Complex.exp_add,
        show π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + -π * Complex.I *
          (((0 : ℕ) : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ) = 0 by simp; ring,
        Complex.exp_zero, one_mul],
      show cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (cexp (-π * Complex.I * (((2 * n + 1 : ℕ) : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) *
          τ.theta10 z) = τ.theta10 z by rw [← mul_assoc, ← Complex.exp_add,
        show π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + -π * Complex.I *
          (((2 * n + 1 : ℕ) : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul],
      Finset.sum_congr rfl (fun r _ ↦ show cexp (-π * Complex.I * (((r + 1 : ℕ) : ℂ) -
        (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z = cexp (-π * Complex.I * ((r : ℂ) - (n : ℂ) +
        1 / 2) ^ 2 * (τ : ℂ)) * τ.theta10 z by push_cast; congr 3; ring)]
    ring
  rw [← mul_assoc (cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ))), hq,
    mul_add (cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)))]
  linear_combination hsum_bd

/-- **Proposition 2.3 `1)(iii)` (`\eqref{eqn:2023-425a3}`)**: for $n \in \mathbb{N}$ and
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} \frac{e^{2\pi i j z} q^{\frac{1}{2} j^2}}
{1 - e^{2\pi i z} q^{j + n + \frac{1}{2}}} = q^{\frac{1}{2}(n + \frac{1}{2})^2}
\left\{ -i\,\vartheta_{10}(\tau, 0)
\frac{\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{01}(\tau, z)} +
\sum_{k=0}^{2n+1} q^{-\frac{1}{2}(k - n - \frac{1}{2})^2} \vartheta_{00}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_pos_half_tau (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (-Complex.I * τ.theta10 0 * (τ.theta10 z * τ.theta11 z / τ.theta01 z) +
          ∑ k ∈ Finset.range (2 * n + 2),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) *
              τ.theta00 z) := by
  let τ' := τ.scalePos (1 / 2) (by norm_num)
  obtain ⟨hz1, hz2, hz1n, hz2n⟩ := halfInt_odd_notMem_pair hz n
  obtain ⟨hadd_sum, _, _⟩ := appellPhi1_half_tau_pair τ ((n : ℂ) + 1 / 2) z hz1n hz2n
  simp_rw [show ∀ j : ℂ, j + ((n : ℂ) + 1 / 2) = j + (n : ℂ) + 1 / 2 by intro; ring] at hadd_sum
  have h1 := appellPhi1_one_zero_half_int_tau τ' n hz1
  have h2 := appellPhi1_one_zero_half_int_tau_add_half τ' n hz2
  have hsum := sum_kacWakimotoTheta_even_parity τ (2 * n + 1) (2 * (n : ℂ) + 1) z
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring, show 2 * n + 1 + 1 = 2 * n + 2 by ring] at hsum
  simp_rw [show ∀ r : ℕ, (r : ℂ) - (2 * (n : ℂ) + 1) / 2 = (r : ℂ) - (n : ℂ) - 1 / 2 by
    intro; ring, show ∀ k : ℂ, k - (2 * (n : ℂ) + 1) = k - 2 * (n : ℂ) - 1 by intro; ring] at hsum
  rw [← hadd_sum, h1, h2, show 2 * (z / 2) = z by ring,
    show cexp (2 * π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ' : ℂ)) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by
      congr 1; simp only [τ', coe_scalePos]; push_cast; ring]
  exact half_mul_add_half_mul (theta_collapse_01_00 τ hz).1 hsum

/-- **Proposition 2.3 `1)(iv)` (`\eqref{eqn:2023-425a4}`)**: for $n \in \mathbb{N}$ and
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} \frac{e^{2\pi i (j + \frac{1}{2}) z} q^{\frac{1}{2}(j + \frac{1}{2})^2}}
{1 - e^{2\pi i z} q^{j + n + \frac{1}{2}}} = q^{\frac{1}{2} n^2}
\left\{ -i\,\vartheta_{00}(\tau, 0)
\frac{\vartheta_{00}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{01}(\tau, z)} +
\sum_{k=0}^{2n} q^{-\frac{1}{2}(k - n)^2} \vartheta_{10}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_pos_half_shift_half_tau (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (-Complex.I * τ.theta00 0 * (τ.theta00 z * τ.theta11 z / τ.theta01 z) +
          ∑ k ∈ Finset.range (2 * n + 1),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ)) * τ.theta10 z) := by
  let τ' := τ.scalePos (1 / 2) (by norm_num)
  obtain ⟨hz1, hz2, hz1n, hz2n⟩ := halfInt_odd_notMem_pair hz n
  obtain ⟨_, hsub_sum, _⟩ := appellPhi1_half_tau_pair τ ((n : ℂ) + 1 / 2) z hz1n hz2n
  have h1 := appellPhi1_one_zero_half_int_tau τ' n hz1
  have h2 := appellPhi1_one_zero_half_int_tau_add_half τ' n hz2
  have hsum := sum_kacWakimotoTheta_odd_parity τ (2 * n + 1) (2 * (n : ℂ) + 1) z
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] at hsum
  simp_rw [show ∀ r : ℕ, (r : ℂ) + 1 / 2 - (2 * (n : ℂ) + 1) / 2 = (r : ℂ) - (n : ℂ) by
    intro; ring, show ∀ k : ℂ, k - (2 * (n : ℂ) + 1) = k - 2 * (n : ℂ) - 1 by intro; ring] at hsum
  have hfac : cexp (π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) *
      (2 * ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ)))) =
      2 * ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) ^ 2 + (j : ℂ) + ((n : ℂ) + 1 / 2)) * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * ((j : ℂ) + ((n : ℂ) + 1 / 2)) * (τ : ℂ))) := by
    rw [mul_left_comm (cexp _) 2, ← tsum_mul_left]
    congr 1; refine tsum_congr fun j ↦ ?_
    rw [← mul_div_assoc, ← Complex.exp_add]; congr 1; · congr 1; ring
    · congr 3; ring
  have hmain := hfac
  rw [← hsub_sum, h1, h2, show 2 * (z / 2) = z by ring,
    show cexp (2 * π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ' : ℂ)) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by
      congr 1; simp only [τ', coe_scalePos]; push_cast; ring,
    half_mul_sub_half_mul (theta_collapse_01_00 τ hz).2 hsum] at hmain
  have hmul := congrArg (cexp (-π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ)) * ·) hmain
  rw [← mul_assoc, ← Complex.exp_add, show -π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ) +
      π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ) = 0 by ring, Complex.exp_zero, one_mul,
    ← mul_assoc, ← Complex.exp_add, show -π * Complex.I * ((n : ℂ) + 1 / 4) * (τ : ℂ) +
      π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
      π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) by ring] at hmul
  exact hmul

private lemma sl21_alt_I_mul_lhs (τ : ℍ) (a b z : ℂ) :
    2 * ∑' j : ℤ,
        cexp (2 * π * Complex.I * ((j : ℂ) + a) * (z + 1 / 2) +
            π * Complex.I * ((j : ℂ) + a) ^ 2 * (τ : ℂ)) /
          (1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
            cexp (2 * π * Complex.I * ((j : ℂ) + b) * (τ : ℂ))) =
      cexp (π * Complex.I * a) *
        (2 * ∑' j : ℤ, (-1 : ℂ) ^ j *
          cexp (2 * π * Complex.I * ((j : ℂ) + a) * z +
              π * Complex.I * ((j : ℂ) + a) ^ 2 * (τ : ℂ)) /
            (1 + cexp (2 * π * Complex.I * z) *
              cexp (2 * π * Complex.I * ((j : ℂ) + b) * (τ : ℂ)))) := by
  rw [mul_left_comm (cexp _) 2]
  conv_rhs => rw [← tsum_mul_left]
  congr 1; refine tsum_congr fun j ↦ ?_
  have hpow : (-1 : ℂ) ^ j = cexp ((j : ℂ) * (π * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hden : 1 - cexp (2 * π * Complex.I * (z + 1 / 2)) *
      cexp (2 * π * Complex.I * ((j : ℂ) + b) * (τ : ℂ)) =
      1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + b) * (τ : ℂ)) := by
    rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hden, mul_div_assoc, ← mul_assoc, hpow, ← Complex.exp_add, ← Complex.exp_add, ← mul_div_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; ring

/-- **Proposition 2.3 `2)(i)` (`\eqref{eqn:2023-425b1}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i j z} q^{\frac{1}{2} j^2}}
{1 + e^{2\pi i z} q^{j + n}} = q^{\frac{1}{2} n^2}
\left\{ i\,\vartheta_{00}(\tau, 0)
\frac{\vartheta_{00}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{10}(\tau, z)} +
\sum_{k=0}^{2n} q^{-\frac{1}{2}(k - n)^2} \vartheta_{01}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_alt_int (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 + cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (Complex.I * τ.theta00 0 * (τ.theta00 z * τ.theta11 z / τ.theta10 z) +
          ∑ k ∈ Finset.range (2 * n + 1),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ)) * τ.theta01 z) := by
  have h := two_mul_tsum_sl21_pos_int τ n hz
  have hl := sl21_alt_I_mul_lhs τ 0 (n : ℂ) z
  simp only [add_zero, mul_zero, Complex.exp_zero, one_mul] at hl
  rw [hl, theta01_add_half, theta10_add_half, theta11_add_half, theta00_add_half] at h
  rw [h]; congr 1; ring

/-- **Proposition 2.3 `2)(ii)` (`\eqref{eqn:2023-425b2}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i (j - \frac{1}{2}) z}
q^{\frac{1}{2}(j - \frac{1}{2})^2}}{1 + e^{2\pi i z} q^{j + n}} = q^{\frac{1}{2}(n + \frac{1}{2})^2}
\left\{ -\vartheta_{10}(\tau, 0)
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{00}(\tau, z)}{\vartheta_{10}(\tau, z)} +
i \sum_{k=0}^{2n+1} q^{-\frac{1}{2}(k - n - \frac{1}{2})^2} \vartheta_{11}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_alt_half_shift (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
            π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) /
          (1 + cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ)) * (τ : ℂ))) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (-τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta10 z) +
          Complex.I * ∑ k ∈ Finset.range (2 * n + 2),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) *
              τ.theta11 z) := by
  have h := two_mul_tsum_sl21_pos_half_shift τ n hz
  have hl := sl21_alt_I_mul_lhs τ (-1 / 2) (n : ℂ) z
  rw [show π * Complex.I * (-1 / 2 : ℂ) = -π / 2 * Complex.I by ring,
    Complex.exp_neg_pi_div_two_mul_I] at hl
  simp_rw [show ∀ j : ℂ, j + (-1 / 2 : ℂ) = j - 1 / 2 by intro; ring] at hl
  rw [hl, theta01_add_half, theta00_add_half, theta11_add_half, theta10_add_half] at h
  have hmul := congrArg (Complex.I * ·) h
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at hmul
  rw [hmul, mul_left_comm Complex.I (cexp _)]
  congr 1; rw [mul_add, Finset.mul_sum]; congr 1
  rw [show Complex.I * (-Complex.I * τ.theta10 0 * (τ.theta00 z * τ.theta01 z / -τ.theta10 z)) =
      (Complex.I * Complex.I) * (τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta10 z)) by
      rw [div_neg, mul_neg]; ring, Complex.I_mul_I]
  ring

/-- **Proposition 2.3 `2)(iii)` (`\eqref{eqn:2023-425b3}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i j z} q^{\frac{1}{2} j^2}}
{1 + e^{2\pi i z} q^{j + n + \frac{1}{2}}} = q^{\frac{1}{2}(n + \frac{1}{2})^2}
\left\{ i\,\vartheta_{10}(\tau, 0)
\frac{\vartheta_{11}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{00}(\tau, z)} +
\sum_{k=0}^{2n+1} q^{-\frac{1}{2}(k - n - \frac{1}{2})^2} \vartheta_{01}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_alt_half_tau (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
          (1 + cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        (Complex.I * τ.theta10 0 * (τ.theta11 z * τ.theta10 z / τ.theta00 z) +
          ∑ k ∈ Finset.range (2 * n + 2),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) *
              τ.theta01 z) := by
  have hz' : (z + 1 / 2) + (τ : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rwa [show (z + 1 / 2) + (τ : ℂ) / 2 = z + (1 + (τ : ℂ)) / 2 by ring]
  have h := two_mul_tsum_sl21_pos_half_tau τ n hz'
  have hl := sl21_alt_I_mul_lhs τ 0 ((n : ℂ) + 1 / 2) z
  simp only [add_zero, mul_zero, Complex.exp_zero, one_mul, ← add_assoc] at hl
  rw [hl, theta10_add_half, theta11_add_half, theta01_add_half, theta00_add_half] at h
  rw [h]; congr 1; ring

/-- **Proposition 2.3 `2)(iv)` (`\eqref{eqn:2023-425b4}`)**: for $n \in \mathbb{N}$ and
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$,
$2 \sum_{j \in \mathbb{Z}} (-1)^j \frac{e^{2\pi i (j + \frac{1}{2}) z}
q^{\frac{1}{2}(j + \frac{1}{2})^2}}{1 + e^{2\pi i z} q^{j + n + \frac{1}{2}}} =
q^{\frac{1}{2} n^2} \left\{ \vartheta_{00}(\tau, 0)
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{00}(\tau, z)} -
i \sum_{k=0}^{2n} q^{-\frac{1}{2}(k - n)^2} \vartheta_{11}(\tau, z) \right\}$. -/
theorem two_mul_tsum_sl21_alt_half_shift_half_tau (τ : ℍ) (n : ℕ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    2 * ∑' j : ℤ, (-1 : ℂ) ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
          (1 + cexp (2 * π * Complex.I * z) *
            cexp (2 * π * Complex.I * ((j : ℂ) + (n : ℂ) + 1 / 2) * (τ : ℂ))) =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) *
        (τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta00 z) -
          Complex.I * ∑ k ∈ Finset.range (2 * n + 1),
            cexp (-π * Complex.I * ((k : ℂ) - (n : ℂ)) ^ 2 * (τ : ℂ)) * τ.theta11 z) := by
  have hz' : (z + 1 / 2) + (τ : ℂ) / 2 ∉ τ.periodPair.lattice := by
    rwa [show (z + 1 / 2) + (τ : ℂ) / 2 = z + (1 + (τ : ℂ)) / 2 by ring]
  have h := two_mul_tsum_sl21_pos_half_shift_half_tau τ n hz'
  have hl := sl21_alt_I_mul_lhs τ (1 / 2) ((n : ℂ) + 1 / 2) z
  rw [show π * Complex.I * (1 / 2 : ℂ) = π / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I] at hl
  simp only [← add_assoc] at hl
  rw [hl, theta00_add_half, theta11_add_half, theta01_add_half, theta10_add_half] at h
  have hmul := congrArg (-Complex.I * ·) h
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
  rw [hmul, mul_left_comm (-Complex.I) (cexp _)]
  congr 1; rw [mul_add, Finset.mul_sum, sub_eq_add_neg]; congr 1
  · rw [show -Complex.I * (-Complex.I * τ.theta00 0 * (τ.theta01 z * -τ.theta10 z / τ.theta00 z)) =
        (Complex.I * Complex.I) * (-τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta00 z)) by
        rw [mul_neg, neg_div, mul_neg]; ring, Complex.I_mul_I]; ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 4. Source Typo Refutation and Concrete Gaussian Non-Vacuity Witnesses -/

/-- Refutation of the print typo in `\eqref{App:eqn:2023-508b}` (line 592 of the source), where
the denominator of $\vartheta_{00}(\tau, 0)$ prints $\eta(\tau / 2)^2 \eta(\tau)^2$ instead of
$\eta(\tau / 2)^2 \eta(2\tau)^2$: at $\tau = i$, $\lVert \eta(2i) \rVert < \lVert \eta(i) \rVert$,
so the two expressions differ. -/
theorem eta_typo_508b_ne_theta00_I :
    η (UpperHalfPlane.I : ℂ) ^ 5 /
        (η ((UpperHalfPlane.I : ℂ) / 2) ^ 2 * η (UpperHalfPlane.I : ℂ) ^ 2) ≠
      UpperHalfPlane.I.theta00 0 := by
  set q := cexp (2 * π * Complex.I * Complex.I)
  have hpi2 : (2 : ℝ) ≤ π := Real.two_le_pi
  have hexp_pi : (3 : ℝ) < Real.exp π := by linarith [Real.add_one_lt_exp Real.pi_ne_zero]
  have hq_lt : ‖q‖ < 1 / 9 := by
    rw [show ‖q‖ = Real.exp (-(2 * π)) by simp [q, Complex.norm_exp], Real.exp_neg,
      show 2 * π = π + π by ring, Real.exp_add, ← sq, one_div,
      inv_lt_inv₀ (by positivity) (by norm_num)]
    nlinarith
  have hq_div : ‖q‖ / (1 - ‖q‖) < π / 12 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hprod : ‖∏' n : ℕ, (1 + q ^ (n + 1))‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
    simpa [mul_neg, mul_one, sub_neg_eq_add] using
      TauCeti.norm_tprod_one_sub_pow_mul_le (by linarith : ‖q‖ < 1) (-1)
  have hη2I_lt : ‖η (2 * Complex.I)‖ < ‖η Complex.I‖ := by
    calc ‖η (2 * Complex.I)‖
        = ‖cexp (π * Complex.I * Complex.I / 12)‖ * ‖η Complex.I‖ *
            ‖∏' n : ℕ, (1 + q ^ (n + 1))‖ := by
          rw [TauCeti.ModularForm.eta_two_mul (by simp : (0 : ℝ) < Complex.I.im),
            norm_mul, norm_mul]
      _ ≤ Real.exp (-(π / 12)) * ‖η Complex.I‖ * Real.exp (‖q‖ / (1 - ‖q‖)) := by
          rw [show ‖cexp (π * Complex.I * Complex.I / 12)‖ = Real.exp (-(π / 12)) by
            simp [Complex.norm_exp, neg_div]]; gcongr
      _ = Real.exp (-(π / 12) + ‖q‖ / (1 - ‖q‖)) * ‖η Complex.I‖ := by rw [Real.exp_add]; ring
      _ < 1 * ‖η Complex.I‖ := mul_lt_mul_of_pos_right
          (Real.exp_lt_one_iff.mpr (by linarith))
          (norm_pos_iff.mpr (ModularForm.eta_ne_zero (by simp)))
      _ = ‖η Complex.I‖ := one_mul _
  have hsq_ne : η (2 * (UpperHalfPlane.I : ℂ)) ^ 2 ≠ η (UpperHalfPlane.I : ℂ) ^ 2 := fun heq ↦ by
    have hnorm := congrArg norm heq; simp only [norm_pow, coe_I] at hnorm
    linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm]
  rw [theta00_zero_eq_eta UpperHalfPlane.I]
  have hηI : η (UpperHalfPlane.I : ℂ) ≠ 0 := ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos
  have hηh : η ((UpperHalfPlane.I : ℂ) / 2) ≠ 0 := ModularForm.eta_ne_zero (by simp)
  have hη2 : η (2 * (UpperHalfPlane.I : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simp)
  intro heq; apply hsq_ne
  have h1 := congrArg ((η (UpperHalfPlane.I : ℂ) ^ 5)⁻¹ * ·) heq
  field_simp [hηI, hηh, hη2] at h1
  rw [mul_comm (UpperHalfPlane.I : ℂ) 2, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hη2)] at h1
  exact h1.symm

private lemma notMem_I_lattice_of_re {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    w ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hab
  have hre : w.re = (b : ℝ) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using
      (congrArg Complex.re hab).symm
  rw [hre] at h0 h1
  have hb0 : (0 : ℤ) < b := by exact_mod_cast h0
  have hb1 : b < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Concrete non-vacuity witness at the Gaussian point $(\tau, z) = (i, 1/3)$: all four Mumford
theta functions are nonvanishing at $(i, 1/3)$—witnessing the non-lattice hypotheses of
Lemma 2.1, Lemma 2.2, and Proposition 2.3—and Lemma 2.1 holds concretely at
$(\tau, m, \ell, z) = (i, 1, 1, 1/3)$. -/
theorem sl21_spec_I_nonvacuity :
    UpperHalfPlane.I.theta11 (1 / 3) ≠ 0 ∧ UpperHalfPlane.I.theta10 (1 / 3) ≠ 0 ∧
    UpperHalfPlane.I.theta01 (1 / 3) ≠ 0 ∧ UpperHalfPlane.I.theta00 (1 / 3) ≠ 0 ∧
    UpperHalfPlane.I.appellPhi1 1 1 0
        ((1 / 3 : ℂ) + (1 : ℕ) / 2 * (UpperHalfPlane.I : ℂ) + (1 : ℤ) / 2)
        ((1 / 3 : ℂ) - (1 : ℕ) / 2 * (UpperHalfPlane.I : ℂ) - (1 : ℤ) / 2) 0 =
      -Complex.I / 2 * (η (UpperHalfPlane.I : ℂ) ^ 3 * UpperHalfPlane.I.theta11 (2 * (1 / 3 : ℂ)) /
          (UpperHalfPlane.I.theta11
              ((1 / 3 : ℂ) + (1 : ℕ) / 2 * (UpperHalfPlane.I : ℂ) + (1 : ℤ) / 2) *
            UpperHalfPlane.I.theta11
              ((1 / 3 : ℂ) - (1 : ℕ) / 2 * (UpperHalfPlane.I : ℂ) - (1 : ℤ) / 2))) +
        1 / 2 * cexp (2 * π * Complex.I * ((1 : ℕ) / 2 : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ)) *
          ∑ k ∈ Finset.range (2 * 1 + 1), (-1 : ℂ) ^ ((1 : ℤ) * (k : ℤ)) *
            cexp (2 * π * Complex.I * (-((k : ℂ) - (1 : ℕ)) ^ 2 / 4) * (UpperHalfPlane.I : ℂ)) *
            UpperHalfPlane.I.kacWakimotoTheta (k : ℝ) 1 (2 * (1 / 3 : ℂ)) := by
  refine ⟨mt (theta11_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp
      (notMem_I_lattice_of_re (by norm_num) (by norm_num)),
    mt (theta10_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp
      (notMem_I_lattice_of_re (by norm_num) (by norm_num)),
    mt (theta01_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp
      (notMem_I_lattice_of_re (by norm_num) (by norm_num)),
    mt (theta00_eq_zero_iff UpperHalfPlane.I (1 / 3)).mp
      (notMem_I_lattice_of_re (by norm_num) (by norm_num)), ?_⟩
  simpa using appellPhi1_halfInt_shift_add_sub_eq UpperHalfPlane.I 1 1
    (notMem_I_lattice_of_re (by norm_num) (by norm_num))

end Papers.arxiv_2305_08618

end
