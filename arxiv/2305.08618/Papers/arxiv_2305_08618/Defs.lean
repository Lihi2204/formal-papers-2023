module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Duplication

/-!
# Definitions of Appell-Type Functions $f_i, g_i, h_i$

This module defines the twelve rank-$1$ Appell-type meromorphic series
$f_1(\tau, z), \dots, f_4(\tau, z)$, $g_1(\tau, z), \dots, g_4(\tau, z)$, and
$h_1(\tau, z), \dots, h_4(\tau, z)$ on $\mathbb{H} \times \mathbb{C}$ studied by Minoru
Wakimoto (`arXiv:2305.08618`), and establishes their convergence and shift laws.

## Main declarations

- `Papers.arxiv_2305_08618.wakimotoF1` .. `Papers.arxiv_2305_08618.wakimotoH4` and `_def`
  lemmas: the twelve
  Appell-type $q$-series with $q^r = \exp(2\pi i r \tau)$.
- `Papers.arxiv_2305_08618.wakimotoF1_eq_appellPhi1` ..
  `Papers.arxiv_2305_08618.wakimotoH4_eq_appellPhi1`,
  `Papers.arxiv_2305_08618.summable_wakimotoF1` ..
  `Papers.arxiv_2305_08618.summable_wakimotoH4`, and
  `Papers.arxiv_2305_08618.hasSum_wakimotoF1` ..
  `Papers.arxiv_2305_08618.hasSum_wakimotoH4`: reductions to
  `UpperHalfPlane.appellPhi1`, unconditional series summability, and `HasSum` convergence.
- `Papers.arxiv_2305_08618.wakimotoF3_eq_wakimotoF1_add_half`,
  `Papers.arxiv_2305_08618.wakimotoF4_add_half`,
  `Papers.arxiv_2305_08618.wakimotoG1_add_half`,
  `Papers.arxiv_2305_08618.wakimotoG4_eq_wakimotoG3_add_half`,
  `Papers.arxiv_2305_08618.wakimotoH3_eq_wakimotoH1_add_half`,
  `Papers.arxiv_2305_08618.wakimotoH2_add_half`, and
  complete $z \mapsto z + 1/2$, $z \mapsto z \mp \tau/2$, and $z \mapsto z + 1$ shift relations.
- `Papers.arxiv_2305_08618.wakimotoF3_zero`, `Papers.arxiv_2305_08618.wakimotoF4_zero`,
  `Papers.arxiv_2305_08618.wakimotoH3_zero`, `Papers.arxiv_2305_08618.wakimotoH4_zero`, and
  `Papers.arxiv_2305_08618.wakimoto_I_nonvacuity`: $z = 0$ evaluations and $\tau = i$ non-vacuity
  witness.

## Source correspondence

- Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{\mathfrak{sl}}(2|1)$ and $\widehat{\mathfrak{osp}}(3|2)$*,
  `main.tex` (`arXiv:2305.08618`), Section `\label{sec:fi:gi:hi}`
  (lines 1169–1315).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Real UpperHalfPlane

open UpperHalfPlane PaperLib.UpperHalfPlane

namespace UpperHalfPlane
export PaperLib.UpperHalfPlane (appellPhi1 theta00 theta01 theta10 theta11)
end UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Definitions and Unfolding Formulas -/

/-- Wakimoto's series
$f_1(\tau, z) = \sum_{j \in \mathbb{Z}} \frac{e^{2\pi i j z} q^{j^2/2}}{1 - e^{2\pi i z} q^j}$. -/
def wakimotoF1 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoF1`. -/
theorem wakimotoF1_def (τ : ℍ) (z : ℂ) : wakimotoF1 τ z =
    ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $f_2(\tau, z)$. -/
def wakimotoF2 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
    π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoF2`. -/
theorem wakimotoF2_def (τ : ℍ) (z : ℂ) : wakimotoF2 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-- Wakimoto's series $f_3(\tau, z)$. -/
def wakimotoF3 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoF3`. -/
theorem wakimotoF3_def (τ : ℍ) (z : ℂ) : wakimotoF3 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $f_4(\tau, z)$. -/
def wakimotoF4 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
    π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoF4`. -/
theorem wakimotoF4_def (τ : ℍ) (z : ℂ) : wakimotoF4 τ z =
    ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-- Wakimoto's series $g_1(\tau, z)$. -/
def wakimotoG1 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
    π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoG1`. -/
theorem wakimotoG1_def (τ : ℍ) (z : ℂ) : wakimotoG1 τ z =
    ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $g_2(\tau, z)$. -/
def wakimotoG2 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
    π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoG2`. -/
theorem wakimotoG2_def (τ : ℍ) (z : ℂ) : wakimotoG2 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $g_3(\tau, z)$. -/
def wakimotoG3 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ,
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoG3`. -/
theorem wakimotoG3_def (τ : ℍ) (z : ℂ) : wakimotoG3 τ z =
    ∑' j : ℤ,
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-- Wakimoto's series $g_4(\tau, z)$. -/
def wakimotoG4 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoG4`. -/
theorem wakimotoG4_def (τ : ℍ) (z : ℂ) : wakimotoG4 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-- Wakimoto's series $h_1(\tau, z)$. -/
def wakimotoH1 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoH1`. -/
theorem wakimotoH1_def (τ : ℍ) (z : ℂ) : wakimotoH1 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $h_2(\tau, z)$. -/
def wakimotoH2 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
    π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoH2`. -/
theorem wakimotoH2_def (τ : ℍ) (z : ℂ) : wakimotoH2 τ z =
    ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-- Wakimoto's series $h_3(\tau, z)$. -/
def wakimotoH3 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoH3`. -/
theorem wakimotoH3_def (τ : ℍ) (z : ℂ) : wakimotoH3 τ z =
    ∑' j : ℤ, cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Wakimoto's series $h_4(\tau, z)$. -/
def wakimotoH4 (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
    π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))

/-- Definitional formula for `Papers.arxiv_2305_08618.wakimotoH4`. -/
theorem wakimotoH4_def (τ : ℍ) (z : ℂ) : wakimotoH4 τ z =
    ∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) := rfl

/-! ### 2. Parametric Appell–Lerch Reduction, Summability, and Convergence -/

private lemma exp_two_pi_I_add_half_eq (z : ℂ) :
    cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
  rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma den_shift_half (τ : ℍ) (z : ℂ) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * (z + 1 / 2)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) =
      1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
  rw [exp_two_pi_I_add_half_eq, neg_mul, sub_neg_eq_add]

private lemma den_shift_half_tau (τ : ℍ) (z : ℂ) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * (z + (τ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) =
      1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) := by
  congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

private lemma den_shift_one_add_tau_div_two (τ : ℍ) (z : ℂ) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * (z + (1 + (τ : ℂ)) / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) =
      1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) := by
  rw [show z + (1 + (τ : ℂ)) / 2 = (z + (τ : ℂ) / 2) + 1 / 2 by ring,
    exp_two_pi_I_add_half_eq, neg_mul, sub_neg_eq_add]
  congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

private lemma appellPhi1_diag_bridge {f : ℤ → ℂ} (c σ : ℂ) (s : ℝ) (τ : ℍ) (z d : ℂ)
    (h : ∀ j : ℤ, f j = c * (σ ^ j *
      (cexp (2 * π * Complex.I * (1 / 2 : ℝ) * (j : ℂ) * ((z + d) + (z - d)) +
        2 * π * Complex.I * (s : ℂ) * (z + d)) *
        cexp (2 * π * Complex.I * ((1 / 2 : ℝ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (2 * π * Complex.I * (z + d)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))) :
    Summable f ∧ ∑' j : ℤ, f j = c * τ.appellPhi1 σ (1 / 2) s (z + d) (z - d) 0 := by
  have hs := (summable_appellPhi1_term σ (by norm_num : (0 : ℝ) < 1 / 2) s τ (z + d)
    (z - d)).mul_left c
  refine ⟨hs.congr fun j ↦ (h j).symm, ?_⟩
  rw [appellPhi1_def, mul_zero, Complex.exp_zero, one_mul, ← tsum_mul_left]
  exact tsum_congr h

private lemma wakimoto_term_match {σ c num den₁ den₂ : ℂ} {s : ℝ} {τ : ℍ} {z d : ℂ} {j : ℤ}
    (hnum : num = c * cexp (2 * π * Complex.I * (1 / 2 : ℝ) * (j : ℂ) * ((z + d) + (z - d)) +
      2 * π * Complex.I * (s : ℂ) * (z + d) +
      2 * π * Complex.I * ((1 / 2 : ℝ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ)))
    (hden : den₁ = den₂) :
    σ ^ j * num / den₁ = c * (σ ^ j *
      (cexp (2 * π * Complex.I * (1 / 2 : ℝ) * (j : ℂ) * ((z + d) + (z - d)) +
        2 * π * Complex.I * (s : ℂ) * (z + d)) *
        cexp (2 * π * Complex.I * ((1 / 2 : ℝ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      den₂) := by
  rw [hnum, hden, Complex.exp_add]; ring

private lemma neg_I_mul_cexp (a : ℂ) : -Complex.I * cexp a = cexp (a - π / 2 * Complex.I) := by
  conv_lhs => lhs; rw [← Complex.exp_neg_pi_div_two_mul_I]
  rw [← Complex.exp_add]; congr 1; ring

private lemma I_mul_cexp (a : ℂ) : Complex.I * cexp a = cexp (a + π / 2 * Complex.I) := by
  conv_lhs => lhs; rw [← Complex.exp_pi_div_two_mul_I]
  rw [← Complex.exp_add]; congr 1; ring

private lemma wakimoto_diag_zero (σ : ℂ) (τ : ℍ) (z d : ℂ) {den : ℤ → ℂ}
    (hden : ∀ j : ℤ, den j =
      1 - cexp (2 * π * Complex.I * (z + d)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :
    Summable (fun j : ℤ ↦ σ ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        den j) ∧
      (∑' j : ℤ, σ ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        den j) = τ.appellPhi1 σ (1 / 2) 0 (z + d) (z - d) 0 := by
  simpa using appellPhi1_diag_bridge 1 σ 0 τ z d fun j ↦
    wakimoto_term_match (by simp; congr 1; ring) (hden j)

private lemma wakimoto_diag_half (σ : ℂ) (τ : ℍ) (z d c : ℂ) {den : ℤ → ℂ}
    (hden : ∀ j : ℤ, den j =
      1 - cexp (2 * π * Complex.I * (z + d)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))
    (hd : (c = 1 ∧ d = (τ : ℂ) / 2) ∨ (c = -Complex.I ∧ d = (1 + (τ : ℂ)) / 2)) :
    Summable (fun j : ℤ ↦ σ ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den j) ∧
      (∑' j : ℤ, σ ^ j * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) / den j) =
      c * cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.appellPhi1 σ (1 / 2) (1 / 2) (z + d) (z - d) 0 := by
  refine appellPhi1_diag_bridge (c * cexp (-π * Complex.I * (τ : ℂ) / 4)) σ (1 / 2) τ z d fun j ↦
    wakimoto_term_match ?_ (hden j)
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [mul_assoc (-Complex.I), ← Complex.exp_add, neg_I_mul_cexp]; congr 1; push_cast; ring

private lemma wakimoto_diag_g12 (σ c : ℂ) (τ : ℍ) (z d : ℂ) {den : ℤ → ℂ}
    (hden : ∀ j : ℤ, den j =
      1 - cexp (2 * π * Complex.I * (z + d)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))
    (hd : (c = 1 ∧ d = 0) ∨ (c = Complex.I ∧ d = 1 / 2)) :
    Summable (fun j : ℤ ↦ σ ^ j *
        cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) / den j) ∧
      (∑' j : ℤ, σ ^ j * cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
        π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) / den j) =
      c * τ.appellPhi1 σ (1 / 2) (-(1 / 2)) (z + d) (z - d) 0 := by
  refine appellPhi1_diag_bridge c σ (-(1 / 2)) τ z d fun j ↦ wakimoto_term_match ?_ (hden j)
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul]; congr 1; push_cast; ring
  · rw [I_mul_cexp]; congr 1; push_cast; ring

private lemma wakimoto_diag_g34 (σ : ℂ) (τ : ℍ) (z d : ℂ) {den : ℤ → ℂ}
    (hden : ∀ j : ℤ, den j =
      1 - cexp (2 * π * Complex.I * (z + d)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :
    Summable (fun j : ℤ ↦ σ ^ j *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) / den j) ∧
      (∑' j : ℤ, σ ^ j * cexp (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) / den j) =
      cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.appellPhi1 σ (1 / 2) 0 (z + d) (z - d) 0 := by
  refine appellPhi1_diag_bridge (cexp (-π * Complex.I * (τ : ℂ) / 4)) σ 0 τ z d fun j ↦
    wakimoto_term_match ?_ (hden j)
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Representation of `wakimotoF1` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoF1_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoF1 τ z = τ.appellPhi1 1 (1 / 2) 0 z z 0 := by
  simpa [wakimotoF1_def] using (wakimoto_diag_zero 1 τ z 0 fun _ ↦ by rw [add_zero]).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoF1`. -/
theorem hasSum_wakimotoF1 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoF1 τ z) := by
  rw [wakimotoF1_def]; simpa using (wakimoto_diag_zero 1 τ z 0 fun _ ↦ by rw [add_zero]).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoF1`. -/
theorem summable_wakimotoF1 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoF1 τ z).summable

/-- Representation of `wakimotoF2` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoF2_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoF2 τ z = -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (1 + (τ : ℂ)) / 2) (z - (1 + (τ : ℂ)) / 2) 0 := by
  rw [wakimotoF2_def]
  exact (wakimoto_diag_half (-1) τ z ((1 + (τ : ℂ)) / 2) (-Complex.I)
    (fun j ↦ (den_shift_one_add_tau_div_two τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoF2`. -/
theorem hasSum_wakimotoF2 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoF2 τ z) := by
  rw [wakimotoF2_def]
  exact (wakimoto_diag_half (-1) τ z ((1 + (τ : ℂ)) / 2) (-Complex.I)
    (fun j ↦ (den_shift_one_add_tau_div_two τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoF2`. -/
theorem summable_wakimotoF2 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoF2 τ z).summable

/-- Representation of `wakimotoF3` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoF3_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoF3 τ z = τ.appellPhi1 (-1) (1 / 2) 0 (z + 1 / 2) (z - 1 / 2) 0 := by
  rw [wakimotoF3_def]
  exact (wakimoto_diag_zero (-1) τ z (1 / 2) fun j ↦ (den_shift_half τ z j).symm).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoF3`. -/
theorem hasSum_wakimotoF3 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoF3 τ z) := by
  rw [wakimotoF3_def]
  exact (wakimoto_diag_zero (-1) τ z (1 / 2) fun j ↦ (den_shift_half τ z j).symm).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoF3`. -/
theorem summable_wakimotoF3 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoF3 τ z).summable

/-- Representation of `wakimotoF4` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoF4_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoF4 τ z = cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 1 (1 / 2) (1 / 2) (z + (τ : ℂ) / 2) (z - (τ : ℂ) / 2) 0 := by
  simpa [wakimotoF4_def] using (wakimoto_diag_half 1 τ z ((τ : ℂ) / 2) 1
    (fun j ↦ (den_shift_half_tau τ z j).symm) (Or.inl ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoF4`. -/
theorem hasSum_wakimotoF4 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoF4 τ z) := by
  rw [wakimotoF4_def]; simpa using (wakimoto_diag_half 1 τ z ((τ : ℂ) / 2) 1
    (fun j ↦ (den_shift_half_tau τ z j).symm) (Or.inl ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoF4`. -/
theorem summable_wakimotoF4 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoF4 τ z).summable

/-- Representation of `wakimotoG1` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoG1_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoG1 τ z = τ.appellPhi1 1 (1 / 2) (-(1 / 2)) z z 0 := by
  simpa [wakimotoG1_def] using
    (wakimoto_diag_g12 1 1 τ z 0 (fun _ ↦ by rw [add_zero]) (Or.inl ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoG1`. -/
theorem hasSum_wakimotoG1 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoG1 τ z) := by
  rw [wakimotoG1_def]; simpa using
    (wakimoto_diag_g12 1 1 τ z 0 (fun _ ↦ by rw [add_zero]) (Or.inl ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoG1`. -/
theorem summable_wakimotoG1 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoG1 τ z).summable

/-- Representation of `wakimotoG2` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoG2_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoG2 τ z =
      Complex.I * τ.appellPhi1 (-1) (1 / 2) (-(1 / 2)) (z + 1 / 2) (z - 1 / 2) 0 := by
  rw [wakimotoG2_def]
  exact (wakimoto_diag_g12 (-1) Complex.I τ z (1 / 2)
    (fun j ↦ (den_shift_half τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoG2`. -/
theorem hasSum_wakimotoG2 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoG2 τ z) := by
  rw [wakimotoG2_def]
  exact (wakimoto_diag_g12 (-1) Complex.I τ z (1 / 2)
    (fun j ↦ (den_shift_half τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoG2`. -/
theorem summable_wakimotoG2 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoG2 τ z).summable

/-- Representation of `wakimotoG3` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoG3_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoG3 τ z = cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 1 (1 / 2) 0 (z + (τ : ℂ) / 2) (z - (τ : ℂ) / 2) 0 := by
  simpa [wakimotoG3_def] using
    (wakimoto_diag_g34 1 τ z ((τ : ℂ) / 2) fun j ↦ (den_shift_half_tau τ z j).symm).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoG3`. -/
theorem hasSum_wakimotoG3 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoG3 τ z) := by
  rw [wakimotoG3_def]; simpa using
    (wakimoto_diag_g34 1 τ z ((τ : ℂ) / 2) fun j ↦ (den_shift_half_tau τ z j).symm).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoG3`. -/
theorem summable_wakimotoG3 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoG3 τ z).summable

/-- Representation of `wakimotoG4` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoG4_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoG4 τ z = cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 (-1) (1 / 2) 0 (z + (1 + (τ : ℂ)) / 2) (z - (1 + (τ : ℂ)) / 2) 0 := by
  rw [wakimotoG4_def]
  exact (wakimoto_diag_g34 (-1) τ z ((1 + (τ : ℂ)) / 2) fun j ↦
    (den_shift_one_add_tau_div_two τ z j).symm).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoG4`. -/
theorem hasSum_wakimotoG4 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoG4 τ z) := by
  rw [wakimotoG4_def]; exact (wakimoto_diag_g34 (-1) τ z ((1 + (τ : ℂ)) / 2) fun j ↦
    (den_shift_one_add_tau_div_two τ z j).symm).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoG4`. -/
theorem summable_wakimotoG4 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoG4 τ z).summable

/-- Representation of `wakimotoH1` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoH1_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoH1 τ z = τ.appellPhi1 (-1) (1 / 2) 0 z z 0 := by
  simpa [wakimotoH1_def] using (wakimoto_diag_zero (-1) τ z 0 fun _ ↦ by rw [add_zero]).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoH1`. -/
theorem hasSum_wakimotoH1 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoH1 τ z) := by
  rw [wakimotoH1_def]
  simpa using (wakimoto_diag_zero (-1) τ z 0 fun _ ↦ by rw [add_zero]).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoH1`. -/
theorem summable_wakimotoH1 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoH1 τ z).summable

/-- Representation of `wakimotoH2` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoH2_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoH2 τ z = cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 (-1) (1 / 2) (1 / 2) (z + (τ : ℂ) / 2) (z - (τ : ℂ) / 2) 0 := by
  simpa [wakimotoH2_def] using (wakimoto_diag_half (-1) τ z ((τ : ℂ) / 2) 1
    (fun j ↦ (den_shift_half_tau τ z j).symm) (Or.inl ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoH2`. -/
theorem hasSum_wakimotoH2 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoH2 τ z) := by
  rw [wakimotoH2_def]; exact (wakimoto_diag_half (-1) τ z ((τ : ℂ) / 2) 1
    (fun j ↦ (den_shift_half_tau τ z j).symm) (Or.inl ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoH2`. -/
theorem summable_wakimotoH2 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦ (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoH2 τ z).summable

/-- Representation of `wakimotoH3` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoH3_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoH3 τ z = τ.appellPhi1 1 (1 / 2) 0 (z + 1 / 2) (z - 1 / 2) 0 := by
  simpa [wakimotoH3_def] using
    (wakimoto_diag_zero 1 τ z (1 / 2) fun j ↦ (den_shift_half τ z j).symm).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoH3`. -/
theorem hasSum_wakimotoH3 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))))
    (wakimotoH3 τ z) := by
  rw [wakimotoH3_def]; simpa using
    (wakimoto_diag_zero 1 τ z (1 / 2) fun j ↦ (den_shift_half τ z j).symm).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoH3`. -/
theorem summable_wakimotoH3 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (hasSum_wakimotoH3 τ z).summable

/-- Representation of `wakimotoH4` via `UpperHalfPlane.appellPhi1`. -/
theorem wakimotoH4_eq_appellPhi1 (τ : ℍ) (z : ℂ) :
    wakimotoH4 τ z = -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4) *
      τ.appellPhi1 1 (1 / 2) (1 / 2) (z + (1 + (τ : ℂ)) / 2) (z - (1 + (τ : ℂ)) / 2) 0 := by
  simpa [wakimotoH4_def] using (wakimoto_diag_half 1 τ z ((1 + (τ : ℂ)) / 2) (-Complex.I)
    (fun j ↦ (den_shift_one_add_tau_div_two τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).2

/-- Series convergence of `Papers.arxiv_2305_08618.wakimotoH4`. -/
theorem hasSum_wakimotoH4 (τ : ℍ) (z : ℂ) : HasSum (fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))))
    (wakimotoH4 τ z) := by
  rw [wakimotoH4_def]; simpa using (wakimoto_diag_half 1 τ z ((1 + (τ : ℂ)) / 2) (-Complex.I)
    (fun j ↦ (den_shift_one_add_tau_div_two τ z j).symm) (Or.inr ⟨rfl, rfl⟩)).1.hasSum

/-- Summability of `Papers.arxiv_2305_08618.wakimotoH4`. -/
theorem summable_wakimotoH4 (τ : ℍ) (z : ℂ) : Summable fun j : ℤ ↦
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) /
    (1 + cexp (2 * π * Complex.I * z) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ))) :=
  (hasSum_wakimotoH4 τ z).summable

/-! ### 3. Half-Period Shifts $z \mapsto z + 1/2$ and Unit Shifts $z \mapsto z + 1$ -/

private lemma exp_int_mul_pi_I (j : ℤ) : cexp ((j : ℂ) * (π * Complex.I)) = (-1 : ℂ) ^ j := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_mul_self (j : ℤ) : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

private lemma mul_neg_one_zpow_div (a : ℂ) (j : ℤ) (x d : ℂ) :
    (-1 : ℂ) ^ j * (a * (-1 : ℂ) ^ j * x) / d = a * (x / d) := by
  rw [mul_comm a ((-1 : ℂ) ^ j), mul_assoc ((-1 : ℂ) ^ j) a x,
    ← mul_assoc ((-1 : ℂ) ^ j) ((-1 : ℂ) ^ j) (a * x), neg_one_zpow_mul_self, one_mul,
    mul_div_assoc]

private lemma exp_add_one (z : ℂ) :
    cexp (2 * π * Complex.I * (z + 1)) = cexp (2 * π * Complex.I * z) := by
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma cexp_add_int_mul_two_pi_I (j : ℤ) (a : ℂ) :
    cexp (2 * π * Complex.I * (j : ℂ) + a) = cexp a := by
  rw [Complex.exp_add, mul_comm (2 * π * Complex.I), Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma cexp_add_half_add_one (j : ℤ) (a : ℂ) :
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) + a) = -cexp a := by
  rw [show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) + a =
      π * Complex.I + (2 * π * Complex.I * (j : ℂ) + a) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, cexp_add_int_mul_two_pi_I]

@[simp, grind =]
theorem wakimotoF1_add_one (τ : ℍ) (z : ℂ) : wakimotoF1 τ (z + 1) = wakimotoF1 τ z := by
  rw [wakimotoF1_def, wakimotoF1_def]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * (j : ℂ) * (z + 1) +
      π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) = 2 * π * Complex.I * (j : ℂ) +
      (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    cexp_add_int_mul_two_pi_I]

@[simp, grind =]
theorem wakimotoF4_add_one (τ : ℍ) (z : ℂ) : wakimotoF4 τ (z + 1) = -wakimotoF4 τ z := by
  rw [wakimotoF4_def, wakimotoF4_def, ← tsum_neg]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1) +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) = 2 * π * Complex.I * ((j : ℂ) + 1 / 2) +
      (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    cexp_add_half_add_one, neg_div]

@[simp, grind =]
theorem wakimotoG1_add_one (τ : ℍ) (z : ℂ) : wakimotoG1 τ (z + 1) = -wakimotoG1 τ z := by
  rw [wakimotoG1_def, wakimotoG1_def, ← tsum_neg]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * ((j : ℂ) - 1 / 2) * (z + 1) +
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ) =
      2 * π * Complex.I * (((j - 1 : ℤ) : ℂ) + 1 / 2) +
      (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
        π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) by push_cast; ring,
    cexp_add_half_add_one, neg_div]

@[simp, grind =]
theorem wakimotoG3_add_one (τ : ℍ) (z : ℂ) : wakimotoG3 τ (z + 1) = wakimotoG3 τ z := by
  rw [wakimotoG3_def, wakimotoG3_def]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * (j : ℂ) * (z + 1) +
      π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ) = 2 * π * Complex.I * (j : ℂ) +
      (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ))
      by ring, cexp_add_int_mul_two_pi_I]

@[simp, grind =]
theorem wakimotoH1_add_one (τ : ℍ) (z : ℂ) : wakimotoH1 τ (z + 1) = wakimotoH1 τ z := by
  rw [wakimotoH1_def, wakimotoH1_def]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * (j : ℂ) * (z + 1) +
      π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) = 2 * π * Complex.I * (j : ℂ) +
      (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    cexp_add_int_mul_two_pi_I]

@[simp, grind =]
theorem wakimotoH2_add_one (τ : ℍ) (z : ℂ) : wakimotoH2 τ (z + 1) = -wakimotoH2 τ z := by
  rw [wakimotoH2_def, wakimotoH2_def, ← tsum_neg]; refine tsum_congr fun j ↦ ?_
  rw [exp_add_one, show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1) +
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) = 2 * π * Complex.I * ((j : ℂ) + 1 / 2) +
      (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    cexp_add_half_add_one, mul_neg, neg_div]

/-- Half-period shift $f_1(\tau, z + 1/2) = f_3(\tau, z)$. -/
theorem wakimotoF1_add_half (τ : ℍ) (z : ℂ) : wakimotoF1 τ (z + 1 / 2) = wakimotoF3 τ z := by
  rw [wakimotoF1_def, wakimotoF3_def]; refine tsum_congr fun j ↦ ?_
  rw [den_shift_half, show 2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) +
      π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) = (j : ℂ) * (π * Complex.I) +
      (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_int_mul_pi_I]

/-- Half-period relation $f_3(\tau, z) = f_1(\tau, z + 1/2)$. -/
theorem wakimotoF3_eq_wakimotoF1_add_half (τ : ℍ) (z : ℂ) :
    wakimotoF3 τ z = wakimotoF1 τ (z + 1 / 2) := (wakimotoF1_add_half τ z).symm

/-- Half-period shift $f_3(\tau, z + 1/2) = f_1(\tau, z)$. -/
theorem wakimotoF3_add_half (τ : ℍ) (z : ℂ) : wakimotoF3 τ (z + 1 / 2) = wakimotoF1 τ z := by
  rw [wakimotoF3_eq_wakimotoF1_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoF1_add_one]

/-- Half-period shift $f_4(\tau, z + 1/2) = i\,f_2(\tau, z)$. -/
theorem wakimotoF4_add_half (τ : ℍ) (z : ℂ) :
    wakimotoF4 τ (z + 1 / 2) = Complex.I * wakimotoF2 τ z := by
  rw [wakimotoF4_def, wakimotoF2_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [exp_two_pi_I_add_half_eq, neg_mul, sub_neg_eq_add,
    show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
      π / 2 * Complex.I + (j : ℂ) * (π * Complex.I) +
        (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_int_mul_pi_I]; ring

/-- Half-period relation $f_2(\tau, z) = -i\,f_4(\tau, z + 1/2)$. -/
theorem wakimotoF2_eq_neg_I_mul_wakimotoF4_add_half (τ : ℍ) (z : ℂ) :
    wakimotoF2 τ z = -Complex.I * wakimotoF4 τ (z + 1 / 2) := by
  rw [wakimotoF4_add_half, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Half-period shift $f_2(\tau, z + 1/2) = i\,f_4(\tau, z)$. -/
theorem wakimotoF2_add_half (τ : ℍ) (z : ℂ) :
    wakimotoF2 τ (z + 1 / 2) = Complex.I * wakimotoF4 τ z := by
  rw [wakimotoF2_eq_neg_I_mul_wakimotoF4_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoF4_add_one, mul_neg, neg_mul, neg_neg]

/-- Half-period shift $g_1(\tau, z + 1/2) = -i\,g_2(\tau, z)$. -/
theorem wakimotoG1_add_half (τ : ℍ) (z : ℂ) :
    wakimotoG1 τ (z + 1 / 2) = -Complex.I * wakimotoG2 τ z := by
  rw [wakimotoG1_def, wakimotoG2_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [den_shift_half,
    show 2 * π * Complex.I * ((j : ℂ) - 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ) =
      -π / 2 * Complex.I + (j : ℂ) * (π * Complex.I) +
        (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, exp_int_mul_pi_I]; ring

/-- Half-period relation $g_2(\tau, z) = i\,g_1(\tau, z + 1/2)$. -/
theorem wakimotoG2_eq_I_mul_wakimotoG1_add_half (τ : ℍ) (z : ℂ) :
    wakimotoG2 τ z = Complex.I * wakimotoG1 τ (z + 1 / 2) := by
  rw [wakimotoG1_add_half, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Half-period shift $g_2(\tau, z + 1/2) = -i\,g_1(\tau, z)$. -/
theorem wakimotoG2_add_half (τ : ℍ) (z : ℂ) :
    wakimotoG2 τ (z + 1 / 2) = -Complex.I * wakimotoG1 τ z := by
  rw [wakimotoG2_eq_I_mul_wakimotoG1_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoG1_add_one, mul_neg, neg_mul]

/-- Half-period shift $g_3(\tau, z + 1/2) = g_4(\tau, z)$. -/
theorem wakimotoG3_add_half (τ : ℍ) (z : ℂ) : wakimotoG3 τ (z + 1 / 2) = wakimotoG4 τ z := by
  rw [wakimotoG3_def, wakimotoG4_def]; refine tsum_congr fun j ↦ ?_
  rw [exp_two_pi_I_add_half_eq, neg_mul, sub_neg_eq_add,
    show 2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ) =
      (j : ℂ) * (π * Complex.I) + (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) by ring,
    Complex.exp_add, exp_int_mul_pi_I]

/-- Half-period relation $g_4(\tau, z) = g_3(\tau, z + 1/2)$. -/
theorem wakimotoG4_eq_wakimotoG3_add_half (τ : ℍ) (z : ℂ) :
    wakimotoG4 τ z = wakimotoG3 τ (z + 1 / 2) := (wakimotoG3_add_half τ z).symm

/-- Half-period shift $g_4(\tau, z + 1/2) = g_3(\tau, z)$. -/
theorem wakimotoG4_add_half (τ : ℍ) (z : ℂ) : wakimotoG4 τ (z + 1 / 2) = wakimotoG3 τ z := by
  rw [wakimotoG4_eq_wakimotoG3_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoG3_add_one]

/-- Half-period shift $h_1(\tau, z + 1/2) = h_3(\tau, z)$. -/
theorem wakimotoH1_add_half (τ : ℍ) (z : ℂ) : wakimotoH1 τ (z + 1 / 2) = wakimotoH3 τ z := by
  rw [wakimotoH1_def, wakimotoH3_def]; refine tsum_congr fun j ↦ ?_
  rw [den_shift_half,
    show 2 * π * Complex.I * (j : ℂ) * (z + 1 / 2) + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) =
      (j : ℂ) * (π * Complex.I) + (2 * π * Complex.I * (j : ℂ) * z +
        π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_int_mul_pi_I, ← mul_assoc, neg_one_zpow_mul_self, one_mul]

/-- Half-period relation $h_3(\tau, z) = h_1(\tau, z + 1/2)$. -/
theorem wakimotoH3_eq_wakimotoH1_add_half (τ : ℍ) (z : ℂ) :
    wakimotoH3 τ z = wakimotoH1 τ (z + 1 / 2) := (wakimotoH1_add_half τ z).symm

/-- Half-period shift $h_3(\tau, z + 1/2) = h_1(\tau, z)$. -/
theorem wakimotoH3_add_half (τ : ℍ) (z : ℂ) : wakimotoH3 τ (z + 1 / 2) = wakimotoH1 τ z := by
  rw [wakimotoH3_eq_wakimotoH1_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoH1_add_one]

/-- Half-period shift $h_2(\tau, z + 1/2) = i\,h_4(\tau, z)$. -/
theorem wakimotoH2_add_half (τ : ℍ) (z : ℂ) :
    wakimotoH2 τ (z + 1 / 2) = Complex.I * wakimotoH4 τ z := by
  rw [wakimotoH2_def, wakimotoH4_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [exp_two_pi_I_add_half_eq, neg_mul, sub_neg_eq_add,
    show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
      π / 2 * Complex.I + (j : ℂ) * (π * Complex.I) +
        (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_int_mul_pi_I,
    mul_neg_one_zpow_div]

/-- Half-period relation $h_4(\tau, z) = -i\,h_2(\tau, z + 1/2)$. -/
theorem wakimotoH4_eq_neg_I_mul_wakimotoH2_add_half (τ : ℍ) (z : ℂ) :
    wakimotoH4 τ z = -Complex.I * wakimotoH2 τ (z + 1 / 2) := by
  rw [wakimotoH2_add_half, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Half-period shift $h_4(\tau, z + 1/2) = i\,h_2(\tau, z)$. -/
theorem wakimotoH4_add_half (τ : ℍ) (z : ℂ) :
    wakimotoH4 τ (z + 1 / 2) = Complex.I * wakimotoH2 τ z := by
  rw [wakimotoH4_eq_neg_I_mul_wakimotoH2_add_half, add_assoc,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, wakimotoH2_add_one, mul_neg, neg_mul, neg_neg]

@[simp, grind =]
theorem wakimotoF2_add_one (τ : ℍ) (z : ℂ) : wakimotoF2 τ (z + 1) = -wakimotoF2 τ z := by
  rw [wakimotoF2_eq_neg_I_mul_wakimotoF4_add_half, add_right_comm, wakimotoF4_add_one, mul_neg,
    ← wakimotoF2_eq_neg_I_mul_wakimotoF4_add_half]

@[simp, grind =]
theorem wakimotoF3_add_one (τ : ℍ) (z : ℂ) : wakimotoF3 τ (z + 1) = wakimotoF3 τ z := by
  rw [wakimotoF3_eq_wakimotoF1_add_half, add_right_comm, wakimotoF1_add_one,
    ← wakimotoF3_eq_wakimotoF1_add_half]

@[simp, grind =]
theorem wakimotoG2_add_one (τ : ℍ) (z : ℂ) : wakimotoG2 τ (z + 1) = -wakimotoG2 τ z := by
  rw [wakimotoG2_eq_I_mul_wakimotoG1_add_half, add_right_comm, wakimotoG1_add_one, mul_neg,
    ← wakimotoG2_eq_I_mul_wakimotoG1_add_half]

@[simp, grind =]
theorem wakimotoG4_add_one (τ : ℍ) (z : ℂ) : wakimotoG4 τ (z + 1) = wakimotoG4 τ z := by
  rw [wakimotoG4_eq_wakimotoG3_add_half, add_right_comm, wakimotoG3_add_one,
    ← wakimotoG4_eq_wakimotoG3_add_half]

@[simp, grind =]
theorem wakimotoH3_add_one (τ : ℍ) (z : ℂ) : wakimotoH3 τ (z + 1) = wakimotoH3 τ z := by
  rw [wakimotoH3_eq_wakimotoH1_add_half, add_right_comm, wakimotoH1_add_one,
    ← wakimotoH3_eq_wakimotoH1_add_half]

@[simp, grind =]
theorem wakimotoH4_add_one (τ : ℍ) (z : ℂ) : wakimotoH4 τ (z + 1) = -wakimotoH4 τ z := by
  rw [wakimotoH4_eq_neg_I_mul_wakimotoH2_add_half, add_right_comm, wakimotoH2_add_one, mul_neg,
    ← wakimotoH4_eq_neg_I_mul_wakimotoH2_add_half]

/-! ### 4. Half-Period Shifts $z \mapsto z \mp \tau / 2$ -/

private lemma exp_sub_half_tau_mul_add_half (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (2 * π * Complex.I * (z - (τ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) =
      cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

private lemma exp_sub_half_tau_mul_succ (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (2 * π * Complex.I * (z - (τ : ℂ) / 2)) *
        cexp (2 * π * Complex.I * (((j + 1 : ℤ) : ℂ)) * (τ : ℂ)) =
      cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma cexp_mul_cexp_div {a b c d : ℂ} (h : c = a + b) :
    cexp c / d = cexp a * (cexp b / d) := by
  rw [h, Complex.exp_add, mul_div_assoc]

private lemma alt_cexp_mul_cexp_div {s a b c d : ℂ} (h : c = a + b) :
    s * cexp c / d = cexp a * (s * cexp b / d) := by
  rw [h, Complex.exp_add]; ring

private lemma exp_sub_half_tau_add_half (τ : ℍ) (z : ℂ) :
    cexp (π * Complex.I * (z + 1 / 2) - π * Complex.I * (τ : ℂ) / 4) =
      Complex.I * cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) := by
  rw [show π * Complex.I * (z + 1 / 2) - π * Complex.I * (τ : ℂ) / 4 =
      π / 2 * Complex.I + (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

private lemma exp_half_tau_inv_eq {τ : ℍ} {z A B : ℂ}
    (h : B = cexp (π * Complex.I * (z + (τ : ℂ) / 2) - π * Complex.I * (τ : ℂ) / 4) * A) :
    A = cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * B := by
  rw [h, ← mul_assoc, ← Complex.exp_add, show (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) +
    (π * Complex.I * (z + (τ : ℂ) / 2) - π * Complex.I * (τ : ℂ) / 4) = 0 by ring,
    Complex.exp_zero, one_mul]

private lemma neg_exp_half_tau_inv_eq {τ : ℍ} {z A B : ℂ}
    (h : B = -cexp (π * Complex.I * (z + (τ : ℂ) / 2) - π * Complex.I * (τ : ℂ) / 4) * A) :
    A = -cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * B := by
  rw [h, ← mul_assoc, neg_mul, mul_neg, neg_neg, ← Complex.exp_add, show (-π * Complex.I * z -
    π * Complex.I * (τ : ℂ) / 4) + (π * Complex.I * (z + (τ : ℂ) / 2) -
    π * Complex.I * (τ : ℂ) / 4) = 0 by ring, Complex.exp_zero, one_mul]

/-- Half-period shift $f_4(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} f_1(\tau, z)$. -/
theorem wakimotoF4_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF4 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF1 τ z := by
  rw [wakimotoF4_def, wakimotoF1_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [exp_sub_half_tau_mul_add_half]; exact cexp_mul_cexp_div (by ring)

/-- Half-period shift $f_1(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} f_4(\tau, z)$. -/
theorem wakimotoF1_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF1 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF4 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoF4_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $f_2(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} f_3(\tau, z)$. -/
theorem wakimotoF2_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF2 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF3 τ z := by
  rw [wakimotoF2_eq_neg_I_mul_wakimotoF4_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoF4_sub_half_tau, wakimotoF1_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $f_3(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} f_2(\tau, z)$. -/
theorem wakimotoF3_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF3 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF2 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoF2_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $f_1(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} f_4(\tau, z)$. -/
theorem wakimotoF1_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF1 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF4 τ z := by
  rw [wakimotoF1_def, wakimotoF4_def, ← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_; simp only [Equiv.coe_addRight]
  rw [exp_sub_half_tau_mul_succ]; exact cexp_mul_cexp_div (by push_cast; ring)

/-- Half-period shift $f_4(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} f_1(\tau, z)$. -/
theorem wakimotoF4_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF4 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF1 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoF1_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $f_3(\tau, z - \tau / 2) = -e^{\pi i z - \pi i \tau / 4} f_2(\tau, z)$. -/
theorem wakimotoF3_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF3 τ (z - (τ : ℂ) / 2) =
      -cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF2 τ z := by
  rw [wakimotoF3_eq_wakimotoF1_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoF1_sub_half_tau, wakimotoF4_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $f_2(\tau, z + \tau / 2) = -e^{-\pi i z - \pi i \tau / 4} f_3(\tau, z)$. -/
theorem wakimotoF2_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoF2 τ (z + (τ : ℂ) / 2) =
      -cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoF3 τ z :=
  neg_exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoF3_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $g_3(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} g_1(\tau, z)$. -/
theorem wakimotoG3_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG3 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG1 τ z := by
  rw [wakimotoG3_def, wakimotoG1_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [exp_sub_half_tau_mul_add_half]; exact cexp_mul_cexp_div (by ring)

/-- Half-period shift $g_1(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} g_3(\tau, z)$. -/
theorem wakimotoG1_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG1 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG3 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoG3_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $g_4(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} g_2(\tau, z)$. -/
theorem wakimotoG4_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG4 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG2 τ z := by
  rw [wakimotoG4_eq_wakimotoG3_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoG3_sub_half_tau, wakimotoG1_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $g_2(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} g_4(\tau, z)$. -/
theorem wakimotoG2_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG2 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG4 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoG4_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $g_1(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} g_3(\tau, z)$. -/
theorem wakimotoG1_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG1 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG3 τ z := by
  rw [wakimotoG1_def, wakimotoG3_def, ← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_; simp only [Equiv.coe_addRight]
  rw [exp_sub_half_tau_mul_succ]; exact cexp_mul_cexp_div (by push_cast; ring)

/-- Half-period shift $g_3(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} g_1(\tau, z)$. -/
theorem wakimotoG3_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG3 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG1 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoG1_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $g_2(\tau, z - \tau / 2) = -e^{\pi i z - \pi i \tau / 4} g_4(\tau, z)$. -/
theorem wakimotoG2_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG2 τ (z - (τ : ℂ) / 2) =
      -cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG4 τ z := by
  rw [wakimotoG2_eq_I_mul_wakimotoG1_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoG1_sub_half_tau, wakimotoG3_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $g_4(\tau, z + \tau / 2) = -e^{-\pi i z - \pi i \tau / 4} g_2(\tau, z)$. -/
theorem wakimotoG4_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoG4 τ (z + (τ : ℂ) / 2) =
      -cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoG2 τ z :=
  neg_exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoG2_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $h_2(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} h_1(\tau, z)$. -/
theorem wakimotoH2_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH2 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH1 τ z := by
  rw [wakimotoH2_def, wakimotoH1_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [exp_sub_half_tau_mul_add_half]; exact alt_cexp_mul_cexp_div (by ring)

/-- Half-period relation $h_1(\tau, z) = e^{-\pi i z + \pi i \tau / 4} h_2(\tau, z - \tau / 2)$. -/
theorem wakimotoH1_eq_exp_mul_wakimotoH2_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH1 τ z =
      cexp (-π * Complex.I * z + π * Complex.I * (τ : ℂ) / 4) * wakimotoH2 τ (z - (τ : ℂ) / 2) := by
  rw [wakimotoH2_sub_half_tau, ← mul_assoc, ← Complex.exp_add,
    show (-π * Complex.I * z + π * Complex.I * (τ : ℂ) / 4) +
      (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) = 0 by ring, Complex.exp_zero, one_mul]

/-- Half-period shift $h_1(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} h_2(\tau, z)$. -/
theorem wakimotoH1_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH1 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH2 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoH2_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $h_4(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} h_3(\tau, z)$. -/
theorem wakimotoH4_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH4 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH3 τ z := by
  rw [wakimotoH4_eq_neg_I_mul_wakimotoH2_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoH2_sub_half_tau, wakimotoH1_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $h_3(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} h_4(\tau, z)$. -/
theorem wakimotoH3_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH3 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH4 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoH4_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $h_3(\tau, z - \tau / 2) = e^{\pi i z - \pi i \tau / 4} h_4(\tau, z)$. -/
theorem wakimotoH3_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH3 τ (z - (τ : ℂ) / 2) =
      cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH4 τ z := by
  rw [wakimotoH3_def, wakimotoH4_def, ← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_; simp only [Equiv.coe_addRight]
  rw [exp_sub_half_tau_mul_succ]; exact cexp_mul_cexp_div (by push_cast; ring)

/-- Half-period shift $h_4(\tau, z + \tau / 2) = e^{-\pi i z - \pi i \tau / 4} h_3(\tau, z)$. -/
theorem wakimotoH4_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH4 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH3 τ z :=
  exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoH3_sub_half_tau τ (z + (τ : ℂ) / 2))

/-- Half-period shift $h_1(\tau, z - \tau / 2) = -e^{\pi i z - \pi i \tau / 4} h_2(\tau, z)$. -/
theorem wakimotoH1_sub_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH1 τ (z - (τ : ℂ) / 2) =
      -cexp (π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH2 τ z := by
  rw [← wakimotoH3_add_half,
    show z - (τ : ℂ) / 2 + 1 / 2 = (z + 1 / 2) - (τ : ℂ) / 2 by ring,
    wakimotoH3_sub_half_tau, wakimotoH4_add_half, exp_sub_half_tau_add_half]
  ring_nf; rw [Complex.I_sq]; ring

/-- Half-period shift $h_2(\tau, z + \tau / 2) = -e^{-\pi i z - \pi i \tau / 4} h_1(\tau, z)$. -/
theorem wakimotoH2_add_half_tau (τ : ℍ) (z : ℂ) :
    wakimotoH2 τ (z + (τ : ℂ) / 2) =
      -cexp (-π * Complex.I * z - π * Complex.I * (τ : ℂ) / 4) * wakimotoH1 τ z :=
  neg_exp_half_tau_inv_eq
    (by simpa [add_sub_cancel_right] using wakimotoH1_sub_half_tau τ (z + (τ : ℂ) / 2))

/-! ### 5. Special Values at $z = 0$ and Concrete Non-Vacuity Witness at $\tau = i$ -/

private lemma one_add_exp_int_mul_ne_zero (τ : ℍ) (j : ℤ) :
    1 + cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  have hz : (1 / 2 : ℂ) ∉ τ.periodPair.lattice := by
    simpa using mt (theta10_eq_zero_iff τ 0).mpr (theta10_zero_ne_zero τ)
  have h := one_sub_exp_add_int_mul_ne_zero hz j
  rwa [show (2 : ℂ) * π * Complex.I * (1 / 2) = π * Complex.I by ring, Complex.exp_pi_mul_I,
    neg_one_mul, sub_neg_eq_add] at h

private lemma one_sub_exp_add_half_mul_ne_zero (τ : ℍ) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) ≠ 0 := by
  have hz : ((τ : ℂ) / 2) ∉ τ.periodPair.lattice := by
    simpa using mt (theta01_eq_zero_iff τ 0).mpr (theta01_zero_ne_zero τ)
  have h := one_sub_exp_add_int_mul_ne_zero hz j
  rwa [← Complex.exp_add,
    show 2 * π * Complex.I * ((τ : ℂ) / 2) + 2 * π * Complex.I * (j : ℂ) * (τ : ℂ) =
      2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ) by ring] at h

private lemma one_add_exp_add_half_mul_ne_zero (τ : ℍ) (j : ℤ) :
    1 + cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) ≠ 0 := by
  have hz : ((1 + (τ : ℂ)) / 2) ∉ τ.periodPair.lattice := by
    simpa using mt (theta00_eq_zero_iff τ 0).mpr (theta00_zero_ne_zero τ)
  have h := one_sub_exp_add_int_mul_ne_zero hz j
  rwa [show (1 + (τ : ℂ)) / 2 = (τ : ℂ) / 2 + 1 / 2 by ring, exp_two_pi_I_add_half_eq,
    neg_mul, sub_neg_eq_add, ← Complex.exp_add,
    show 2 * π * Complex.I * ((τ : ℂ) / 2) + 2 * π * Complex.I * (j : ℂ) * (τ : ℂ) =
      2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ) by ring] at h

private lemma div_one_add_add_div_one_add_inv {A w : ℂ} (hw : w ≠ 0) (h1 : 1 + w ≠ 0) :
    A / (1 + w) + A / (1 + w⁻¹) = A := by
  rw [show 1 + w⁻¹ = (1 + w) * w⁻¹ by rw [add_mul, mul_inv_cancel₀ hw, one_mul, add_comm],
    div_mul_eq_div_div, div_inv_eq_mul, ← mul_div_right_comm, ← add_div,
    show A + A * w = A * (1 + w) by ring, mul_div_cancel_right₀ _ h1]

private lemma div_one_sub_add_div_one_sub_inv {A w : ℂ} (hw : w ≠ 0) (h1 : 1 - w ≠ 0) :
    A / (1 - w) + A / (1 - w⁻¹) = A := by
  rw [show 1 - w⁻¹ = -(1 - w) * w⁻¹ by rw [neg_mul, sub_mul, mul_inv_cancel₀ hw, one_mul]; ring,
    div_mul_eq_div_div, div_neg, div_inv_eq_mul, neg_mul, ← mul_div_right_comm, ← sub_eq_add_neg,
    ← sub_div, show A - A * w = A * (1 - w) by ring, mul_div_cancel_right₀ _ h1]

private lemma neg_one_zpow_neg (j : ℤ) : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private def reflectSubOne : ℤ ≃ ℤ where
  toFun j := -1 - j
  invFun j := -1 - j
  left_inv j := by dsimp only; omega
  right_inv j := by dsimp only; omega

/-- Evaluation at $z = 0$: $f_3(\tau, 0) = \theta_{01}(\tau, 0) / 2$. -/
theorem wakimotoF3_zero (τ : ℍ) : wakimotoF3 τ 0 = τ.theta01 0 / 2 := by
  have hs := hasSum_wakimotoF3 τ 0
  have h2 : wakimotoF3 τ 0 + wakimotoF3 τ 0 = τ.theta01 0 :=
    (hs.add ((Equiv.neg ℤ).hasSum_iff.mpr hs)).unique ((hasSum_theta01 τ 0).congr_fun fun j ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, mul_zero, zero_add,
        Complex.exp_zero, one_mul, neg_one_zpow_neg, neg_sq]
      rw [show 2 * π * Complex.I * -(j : ℂ) * (τ : ℂ) = -(2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
        by ring, Complex.exp_neg,
        div_one_add_add_div_one_add_inv (Complex.exp_ne_zero _) (one_add_exp_int_mul_ne_zero τ j),
        show (-1 : ℂ) ^ j * cexp (π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) =
          cexp (π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (j : ℂ) * (1 / 2))
          by rw [← exp_int_mul_pi_I, ← Complex.exp_add]; congr 1; ring])
  linear_combination h2 / 2

/-- Nonvanishing of $f_3(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem wakimotoF3_zero_ne_zero (τ : ℍ) : wakimotoF3 τ 0 ≠ 0 := by
  rw [wakimotoF3_zero]; exact div_ne_zero (theta01_zero_ne_zero τ) two_ne_zero

/-- Evaluation at $z = 0$: $f_4(\tau, 0) = \theta_{10}(\tau, 0) / 2$. -/
theorem wakimotoF4_zero (τ : ℍ) : wakimotoF4 τ 0 = τ.theta10 0 / 2 := by
  have hs := hasSum_wakimotoF4 τ 0
  have h2 : wakimotoF4 τ 0 + wakimotoF4 τ 0 = τ.theta10 0 :=
    (hs.add (reflectSubOne.hasSum_iff.mpr hs)).unique ((hasSum_theta10 τ 0).congr_fun fun j ↦ by
      simp only [Function.comp_def, reflectSubOne, Equiv.coe_fn_mk, mul_zero, zero_add, add_zero,
        Complex.exp_zero, one_mul]
      rw [show ((-1 - j : ℤ) : ℂ) + 1 / 2 = -((j : ℂ) + 1 / 2) by push_cast; ring, neg_sq,
        show 2 * π * Complex.I * -((j : ℂ) + 1 / 2) * (τ : ℂ) =
          -(2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) by ring, Complex.exp_neg]
      exact div_one_sub_add_div_one_sub_inv (Complex.exp_ne_zero _)
        (one_sub_exp_add_half_mul_ne_zero τ j))
  linear_combination h2 / 2

/-- Nonvanishing of $f_4(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem wakimotoF4_zero_ne_zero (τ : ℍ) : wakimotoF4 τ 0 ≠ 0 := by
  rw [wakimotoF4_zero]; exact div_ne_zero (theta10_zero_ne_zero τ) two_ne_zero

/-- Evaluation at $z = 0$: $h_3(\tau, 0) = \theta_{00}(\tau, 0) / 2$. -/
theorem wakimotoH3_zero (τ : ℍ) : wakimotoH3 τ 0 = τ.theta00 0 / 2 := by
  have hs := hasSum_wakimotoH3 τ 0
  have h2 : wakimotoH3 τ 0 + wakimotoH3 τ 0 = τ.theta00 0 :=
    (hs.add ((Equiv.neg ℤ).hasSum_iff.mpr hs)).unique ((hasSum_theta00 τ 0).congr_fun fun j ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, mul_zero, zero_add, add_zero,
        Complex.exp_zero, one_mul, neg_sq]
      rw [show 2 * π * Complex.I * -(j : ℂ) * (τ : ℂ) = -(2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
        by ring, Complex.exp_neg]
      exact div_one_add_add_div_one_add_inv (Complex.exp_ne_zero _)
        (one_add_exp_int_mul_ne_zero τ j))
  linear_combination h2 / 2

/-- Nonvanishing of $h_3(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem wakimotoH3_zero_ne_zero (τ : ℍ) : wakimotoH3 τ 0 ≠ 0 := by
  rw [wakimotoH3_zero]; exact div_ne_zero (theta00_zero_ne_zero τ) two_ne_zero

/-- Evaluation at $z = 0$: $h_4(\tau, 0) = \theta_{10}(\tau, 0) / 2$. -/
theorem wakimotoH4_zero (τ : ℍ) : wakimotoH4 τ 0 = τ.theta10 0 / 2 := by
  have hs := hasSum_wakimotoH4 τ 0
  have h2 : wakimotoH4 τ 0 + wakimotoH4 τ 0 = τ.theta10 0 :=
    (hs.add (reflectSubOne.hasSum_iff.mpr hs)).unique ((hasSum_theta10 τ 0).congr_fun fun j ↦ by
      simp only [Function.comp_def, reflectSubOne, Equiv.coe_fn_mk, mul_zero, zero_add, add_zero,
        Complex.exp_zero, one_mul]
      rw [show ((-1 - j : ℤ) : ℂ) + 1 / 2 = -((j : ℂ) + 1 / 2) by push_cast; ring, neg_sq,
        show 2 * π * Complex.I * -((j : ℂ) + 1 / 2) * (τ : ℂ) =
          -(2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) by ring, Complex.exp_neg]
      exact div_one_add_add_div_one_add_inv (Complex.exp_ne_zero _)
        (one_add_exp_add_half_mul_ne_zero τ j))
  linear_combination h2 / 2

/-- Nonvanishing of $h_4(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem wakimotoH4_zero_ne_zero (τ : ℍ) : wakimotoH4 τ 0 ≠ 0 := by
  rw [wakimotoH4_zero]; exact div_ne_zero (theta10_zero_ne_zero τ) two_ne_zero

private lemma ne_zero_of_dominant_zero {f : ℤ → ℂ} {S : ℂ} (hs : HasSum f S) (C r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ j : ℤ, j ≠ 0 → ‖f j‖ ≤ C * r ^ j.natAbs)
    (hdom : C * (2 * r / (1 - r)) < ‖f 0‖) : S ≠ 0 := by
  intro hS; subst hS; let g : ℤ → ℂ := fun j ↦ if j = 0 then 0 else f j
  have hg : HasSum g (-f 0) := by
    simpa [g] using (hs.sub (hasSum_ite_eq (0 : ℤ) (f 0))).congr_fun fun j ↦ by
      by_cases hj : j = 0 <;> simp [hj]
  let u : ℤ → ℝ := fun j ↦ if j = 0 then 0 else C * r ^ j.natAbs
  have hgeom : HasSum (fun n : ℕ ↦ C * r ^ (n + 1)) (C * (r / (1 - r))) := by
    simpa only [pow_succ', mul_assoc, div_eq_mul_inv] using
      ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).mul_left C
  have hu_pos : HasSum (fun n : ℕ ↦ u (n : ℤ)) (C * (r / (1 - r))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, u, ↓reduceIte, sub_zero]
    refine hgeom.congr_fun fun n ↦ ?_
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have habs : ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
    simp only [hne, ↓reduceIte, habs]
  have hu_neg : HasSum (fun n : ℕ ↦ u (-(n + 1 : ℤ))) (C * (r / (1 - r))) := by
    refine hgeom.congr_fun fun n ↦ ?_
    have hne : -(n + 1 : ℤ) ≠ 0 := by omega
    have habs : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    simp only [u, hne, ↓reduceIte, habs]
  have hu : HasSum u (C * (2 * r / (1 - r))) := by
    convert HasSum.of_nat_of_neg_add_one hu_pos hu_neg using 1; ring
  have hle : ∀ j : ℤ, ‖g j‖ ≤ u j := fun j ↦ by
    by_cases hj : j = 0 <;> simp [g, u, hj, hbound]
  have hg_norm : Summable fun j ↦ ‖g j‖ :=
    hu.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hle_sum : ‖f 0‖ ≤ C * (2 * r / (1 - r)) := calc
    ‖f 0‖ = ‖-f 0‖ := (norm_neg _).symm
    _ = ‖∑' j : ℤ, g j‖ := by rw [hg.tsum_eq]
    _ ≤ ∑' j : ℤ, ‖g j‖ := norm_tsum_le_tsum_norm hg_norm
    _ ≤ ∑' j : ℤ, u j := hg_norm.tsum_le_tsum hle hu.summable
    _ = C * (2 * r / (1 - r)) := hu.tsum_eq
  linarith

private lemma six_lt_exp_pi : (6 : ℝ) < Real.exp π := by
  have h2 : (2 : ℝ) ≤ π := Real.two_le_pi
  have hsum := Real.sum_le_exp_of_nonneg Real.pi_pos.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have h3 : (3 : ℕ).factorial = 6 := rfl
  rw [h3] at hsum; norm_num at hsum; nlinarith [sq_nonneg π]

private lemma exp_I_quad_norm (j : ℤ) :
    ‖cexp (2 * π * Complex.I * (j : ℂ) * 0 +
      π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (UpperHalfPlane.I : ℂ))‖ =
      Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) := by
  rw [show 2 * π * Complex.I * (j : ℂ) * 0 +
      π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (UpperHalfPlane.I : ℂ) =
      ((π / 4 + (-π * (j : ℝ) ^ 2) : ℝ) : ℂ) by
      simp only [mul_zero, zero_add, coe_I]; push_cast
      rw [show ↑π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * Complex.I =
        ↑π * ((j : ℂ) ^ 2 - 1 / 4) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_add]

private lemma exp_I_den_eq_real (j : ℤ) :
    cexp (2 * π * Complex.I * 0) *
      cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (UpperHalfPlane.I : ℂ)) =
      ((Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
  rw [mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_exp]; congr 1
  simp only [coe_I]; push_cast
  rw [show 2 * ↑π * Complex.I * ((j : ℂ) + 1 / 2) * Complex.I =
    2 * ↑π * ((j : ℂ) + 1 / 2) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring

private lemma natAbs_le_sq {j : ℤ} (hj : j ≠ 0) : (j.natAbs : ℝ) ≤ (j : ℝ) ^ 2 := by
  have hnat : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  rw [hnat]; nlinarith [sq_abs (j : ℝ)]

private lemma natAbs_le_sq_sub {j : ℤ} (hj : j < 0) :
    (j.natAbs : ℝ) ≤ (j : ℝ) ^ 2 - 2 * ((j : ℝ) + 1 / 2) := by
  have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
  have hnat : (j.natAbs : ℝ) = -(j : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (by exact_mod_cast hj), Int.cast_neg]
  rw [hnat]; nlinarith

private lemma wakimotoG34_I_zero_ne_zero {S : ℂ} {sNum sDen : ℝ}
    (hsn : sNum = 1 ∨ sNum = -1) (hsd : sDen = 1 ∨ sDen = -1)
    (hs : HasSum (fun j : ℤ ↦ ((sNum : ℂ) ^ j) *
      cexp (2 * π * Complex.I * (j : ℂ) * 0 +
        π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (UpperHalfPlane.I : ℂ)) /
      (1 + (sDen : ℂ) * cexp (2 * π * Complex.I * 0) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (UpperHalfPlane.I : ℂ)))) S) :
    S ≠ 0 := by
  set r := Real.exp (-π); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr16 : r < 1 / 6 := by
    rw [show r = (Real.exp π)⁻¹ from Real.exp_neg π]
    exact ((inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr six_lt_exp_pi).trans_eq (by norm_num)
  have hnorm_s : ∀ j : ℤ, ‖(sNum : ℂ) ^ j‖ = 1 := fun j ↦ by rcases hsn with rfl | rfl <;> simp
  have h_abs_sDen : |sDen| = 1 := by rcases hsd with rfl | rfl <;> norm_num
  refine ne_zero_of_dominant_zero hs ((6 / 5 : ℝ) * Real.exp (π / 4)) r hr0 (by linarith)
    (fun j hj ↦ ?_) ?_
  · rw [norm_div, norm_mul, hnorm_s, one_mul, exp_I_quad_norm, mul_assoc (sDen : ℂ),
      exp_I_den_eq_real, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs]
    have hr_pow : ∀ {k : ℝ}, (j.natAbs : ℝ) ≤ k → Real.exp (-π * k) ≤ r ^ j.natAbs := fun hk ↦ by
      rw [show r ^ j.natAbs = Real.exp (-π * (j.natAbs : ℝ)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rcases lt_or_gt_of_ne hj with hjneg | hjpos
    · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have hE : 6 ≤ Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) :=
        six_lt_exp_pi.le.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
      have hden : 5 / 6 * Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) ≤
          |1 + sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))| := by
        have h2 : |sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))| =
            Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) := by
          rw [abs_mul, h_abs_sDen, one_mul, abs_of_pos (Real.exp_pos _)]
        have h3 := abs_sub_abs_le_abs_sub (sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))) (-1)
        rw [abs_neg, abs_one, sub_neg_eq_add, add_comm (sDen * _) 1, h2] at h3; linarith
      have hexp := hr_pow (natAbs_le_sq_sub hjneg)
      rw [show Real.exp (-π * ((j : ℝ) ^ 2 - 2 * ((j : ℝ) + 1 / 2))) =
          Real.exp (-π * (j : ℝ) ^ 2) / Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) by
          rw [← Real.exp_sub]; congr 1; ring] at hexp
      calc Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) /
            |1 + sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))|
          ≤ Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) /
            (5 / 6 * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 6 / 5 * Real.exp (π / 4) *
            (Real.exp (-π * (j : ℝ) ^ 2) / Real.exp (-2 * π * ((j : ℝ) + 1 / 2))) := by ring
        _ ≤ 6 / 5 * Real.exp (π / 4) * r ^ j.natAbs := by gcongr
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have hden : 5 / 6 ≤ |1 + sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))| := by
        have hu : Real.exp (-2 * π * ((j : ℝ) + 1 / 2)) ≤ r :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have h2 : |sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))| ≤ r := by
          rw [abs_mul, h_abs_sDen, one_mul, abs_of_pos (Real.exp_pos _)]; exact hu
        have h3 := abs_sub_abs_le_abs_sub (1 : ℝ) (-(sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))))
        rw [abs_one, abs_neg, sub_neg_eq_add] at h3; linarith
      have hexp := hr_pow (natAbs_le_sq hj)
      calc Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) /
            |1 + sDen * Real.exp (-2 * π * ((j : ℝ) + 1 / 2))|
          ≤ Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) / (5 / 6) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 6 / 5 * Real.exp (π / 4) * Real.exp (-π * (j : ℝ) ^ 2) := by ring
        _ ≤ 6 / 5 * Real.exp (π / 4) * r ^ j.natAbs := by gcongr
  · rw [norm_div, norm_mul, hnorm_s, one_mul, exp_I_quad_norm, mul_assoc (sDen : ℂ),
      exp_I_den_eq_real, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, Int.cast_zero, sq, mul_zero, mul_zero, Real.exp_zero,
      mul_one, zero_add, show -2 * π * (1 / 2 : ℝ) = -π by ring]
    have hden_ub : |1 + sDen * r| ≤ 7 / 6 := by
      refine (abs_add_le 1 (sDen * r)).trans ?_
      rw [abs_one, abs_mul, h_abs_sDen, one_mul, abs_of_pos (Real.exp_pos _)]; linarith
    have hden_pos : 0 < |1 + sDen * r| := abs_pos.mpr (by rcases hsd with rfl | rfl <;> linarith)
    have hratio : 2 * r / (1 - r) < 2 / 5 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 : 6 / 7 * Real.exp (π / 4) ≤ Real.exp (π / 4) / |1 + sDen * r| := by
      rw [le_div_iff₀ hden_pos]; nlinarith [Real.exp_pos (π / 4)]
    nlinarith [Real.exp_pos (π / 4)]

private lemma notMem_I_lattice_of_re {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    z ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem; obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hmn
  have hre : (n : ℝ) = z.re := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hmn
  have hn0 : 0 < n := by exact_mod_cast (hre.symm ▸ hz0 : (0 : ℝ) < n)
  have hn1 : n < 1 := by exact_mod_cast (hre.symm ▸ hz1 : (n : ℝ) < 1)
  omega

/-- Concrete non-vacuity witness at $\tau = i$: at $z = 1/3$, all four half-period shifts avoid the
period lattice $\mathbb{Z}i + \mathbb{Z}$, all twelve series converge and satisfy their half-period
relations, and at $z = 0$ all six regular-at-origin series $f_3, f_4, g_3, g_4, h_3, h_4$ are
nonzero. -/
theorem wakimoto_I_nonvacuity :
    (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + 1 / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 ∉ UpperHalfPlane.I.periodPair.lattice ∧
    wakimotoF3 UpperHalfPlane.I (1 / 3) = wakimotoF1 UpperHalfPlane.I (1 / 3 + 1 / 2) ∧
    wakimotoF4 UpperHalfPlane.I (1 / 3 + 1 / 2) = Complex.I * wakimotoF2 UpperHalfPlane.I (1 / 3) ∧
    wakimotoG1 UpperHalfPlane.I (1 / 3 + 1 / 2) =
      -Complex.I * wakimotoG2 UpperHalfPlane.I (1 / 3) ∧
    wakimotoG4 UpperHalfPlane.I (1 / 3) = wakimotoG3 UpperHalfPlane.I (1 / 3 + 1 / 2) ∧
    wakimotoH3 UpperHalfPlane.I (1 / 3) = wakimotoH1 UpperHalfPlane.I (1 / 3 + 1 / 2) ∧
    wakimotoH2 UpperHalfPlane.I (1 / 3 + 1 / 2) = Complex.I * wakimotoH4 UpperHalfPlane.I (1 / 3) ∧
    wakimotoF3 UpperHalfPlane.I 0 ≠ 0 ∧
    wakimotoF4 UpperHalfPlane.I 0 ≠ 0 ∧
    wakimotoG3 UpperHalfPlane.I 0 ≠ 0 ∧
    wakimotoG4 UpperHalfPlane.I 0 ≠ 0 ∧
    wakimotoH3 UpperHalfPlane.I 0 ≠ 0 ∧
    wakimotoH4 UpperHalfPlane.I 0 ≠ 0 := by
  have hz0 : (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by norm_num) (by norm_num)
  have hz1 : (1 / 3 : ℂ) + 1 / 2 ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by norm_num) (by norm_num)
  have hz2 : (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by simp) (by simp; norm_num)
  have hz3 : (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by simp; norm_num) (by simp; norm_num)
  have hg3 : wakimotoG3 UpperHalfPlane.I 0 ≠ 0 :=
    wakimotoG34_I_zero_ne_zero (Or.inl rfl) (Or.inr rfl)
      ((hasSum_wakimotoG3 UpperHalfPlane.I 0).congr_fun fun j ↦ by simp [sub_eq_add_neg])
  have hg4 : wakimotoG4 UpperHalfPlane.I 0 ≠ 0 :=
    wakimotoG34_I_zero_ne_zero (Or.inr rfl) (Or.inl rfl)
      ((hasSum_wakimotoG4 UpperHalfPlane.I 0).congr_fun fun j ↦ by simp)
  exact ⟨hz0, hz1, hz2, hz3,
    wakimotoF3_eq_wakimotoF1_add_half UpperHalfPlane.I (1 / 3),
    wakimotoF4_add_half UpperHalfPlane.I (1 / 3),
    wakimotoG1_add_half UpperHalfPlane.I (1 / 3),
    wakimotoG4_eq_wakimotoG3_add_half UpperHalfPlane.I (1 / 3),
    wakimotoH3_eq_wakimotoH1_add_half UpperHalfPlane.I (1 / 3),
    wakimotoH2_add_half UpperHalfPlane.I (1 / 3),
    wakimotoF3_zero_ne_zero UpperHalfPlane.I,
    wakimotoF4_zero_ne_zero UpperHalfPlane.I,
    hg3, hg4,
    wakimotoH3_zero_ne_zero UpperHalfPlane.I,
    wakimotoH4_zero_ne_zero UpperHalfPlane.I⟩

end Papers.arxiv_2305_08618

end
