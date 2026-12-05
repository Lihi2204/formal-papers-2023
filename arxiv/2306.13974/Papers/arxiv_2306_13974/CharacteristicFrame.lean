module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Characteristic Frame and Directional Derivatives for Steady Supersonic RMHD

Characteristic eigenvalues, Mach angle, normalized characteristic directional derivatives, and
the commutator identity for the 2D steady supersonic relativistic magnetohydrodynamics (RMHD)
quasilinear system following Barthwal and Raja Sekhar (`arXiv:2306.13974v1`).

## Main declarations

* `machComp`, `properMach`, `charEigenvaluePlus`, `charEigenvalueMinus`, `machAngle`,
  `properMach_sq_eq`, `charEigenvaluePlus_eq_tan`, `charEigenvalueMinus_eq_tan`,
  `quasilinear_iff_characteristic_eqs`, `quasilinear_iff_normalized_char_eqs`.
* `dirDeriv`, `dirDerivPlus`, `dirDerivMinus`, `dirDerivStream`, `dirDerivNormal`,
  `partialFst_eq_dirDeriv`, `partialSnd_eq_dirDeriv`, `dirDerivStream_eq_dirDeriv`,
  `dirDerivNormal_eq_dirDeriv`, `dirDeriv_commutator`.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`):
  * Section 2 (`\eqref{eq: 2.16}`–`\eqref{eq: 2.18}`, lines 289–332): `machComp`, `properMach`,
    `charEigenvaluePlus`, `charEigenvalueMinus`, `machAngle`, `properMach_sq_eq`,
    `charEigenvaluePlus_eq_tan`, `charEigenvalueMinus_eq_tan`,
    `quasilinear_iff_characteristic_eqs`, `quasilinear_iff_normalized_char_eqs`.
  * Section 2.1 (`\eqref{eq: 2.23}`–`\eqref{eq: 2.29}`, lines 350–415): `dirDeriv`,
    `dirDerivPlus`, `dirDerivMinus`, `dirDerivStream`, `dirDerivNormal`,
    `partialFst_eq_dirDeriv`, `partialSnd_eq_dirDeriv`, `dirDerivStream_eq_dirDeriv`,
    `dirDerivNormal_eq_dirDeriv`, `dirDeriv_commutator`.

## Formalization Notes

None for the characteristic frame and commutator identities formalized in this module (the
upstream continuity-equation discrepancy between `w` and `c_f` for `κ₀ ≠ 0` is documented in
`RelativisticMHD`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Set

/-! ### 1. Quasilinear Hyperbolic System, Eigenvalues, and Mach Angle -/

/-- Proper Mach component `M_comp = γ(q) * comp / (w * γ(w))`. -/
def machComp (q w comp : ℝ) : ℝ := lorentzFactor q * comp / (w * lorentzFactor w)
/-- Proper Mach number `M = γ(q) * q / (w * γ(w))`. -/
def properMach (q w : ℝ) : ℝ := lorentzFactor q * q / (w * lorentzFactor w)
/-- Positive characteristic eigenvalue `Λ_+ = (M₁ M₂ + √(M₁^2 + M₂^2 - 1)) / (M₁^2 - 1)`. -/
def charEigenvaluePlus (M₁ M₂ : ℝ) : ℝ :=
  (M₁ * M₂ + Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1)) / (M₁ ^ 2 - 1)
/-- Negative characteristic eigenvalue `Λ_- = (M₁ M₂ - √(M₁^2 + M₂^2 - 1)) / (M₁^2 - 1)`. -/
def charEigenvalueMinus (M₁ M₂ : ℝ) : ℝ :=
  (M₁ * M₂ - Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1)) / (M₁ ^ 2 - 1)
/-- Mach angle `ω = arcsin (M⁻¹)`, satisfying `sin ω = M⁻¹` for `M ≥ 1`. -/
def machAngle (M : ℝ) : ℝ := Real.arcsin M⁻¹

theorem machComp_def (q w comp : ℝ) :
    machComp q w comp = lorentzFactor q * comp / (w * lorentzFactor w) := by rfl
theorem properMach_def (q w : ℝ) :
    properMach q w = lorentzFactor q * q / (w * lorentzFactor w) := by rfl
theorem charEigenvaluePlus_def (M₁ M₂ : ℝ) :
    charEigenvaluePlus M₁ M₂ =
      (M₁ * M₂ + Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1)) / (M₁ ^ 2 - 1) := by rfl
theorem charEigenvalueMinus_def (M₁ M₂ : ℝ) :
    charEigenvalueMinus M₁ M₂ =
      (M₁ * M₂ - Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1)) / (M₁ ^ 2 - 1) := by rfl
theorem machAngle_def (M : ℝ) : machAngle M = Real.arcsin M⁻¹ := by rfl

/-- At the sonic speed `q = w ∈ (0, 1)`, the proper Mach number equals `1`. -/
theorem properMach_self {w : ℝ} (hw0 : 0 < w) (hw1 : w ^ 2 < 1) : properMach w w = 1 := by
  rw [properMach_def, mul_comm (lorentzFactor w) w,
    div_self (mul_ne_zero (ne_of_gt hw0) (ne_of_gt (lorentzFactor_pos hw1)))]

/-- Strict positivity of the proper Mach number for positive subluminal speeds `q, w`. -/
theorem properMach_pos {q w : ℝ} (hq0 : 0 < q) (hq1 : q ^ 2 < 1)
    (hw0 : 0 < w) (hw1 : w ^ 2 < 1) : 0 < properMach q w :=
  div_pos (mul_pos (lorentzFactor_pos hq1) hq0) (mul_pos hw0 (lorentzFactor_pos hw1))

/-- Polar decomposition of the horizontal Mach component: `M₁ = M cos θ`. -/
theorem machComp_cos (q w θ : ℝ) :
    machComp q w (q * Real.cos θ) = properMach q w * Real.cos θ := by
  rw [machComp_def, properMach_def]; ring

/-- Polar decomposition of the vertical Mach component: `M₂ = M sin θ`. -/
theorem machComp_sin (q w θ : ℝ) :
    machComp q w (q * Real.sin θ) = properMach q w * Real.sin θ := by
  rw [machComp_def, properMach_def]; ring

/-- Squared proper Mach identity `M₁^2 + M₂^2 = M^2` whenever `u^2 + v^2 = q^2`. -/
theorem properMach_sq_eq {q w u v : ℝ} (huv : u ^ 2 + v ^ 2 = q ^ 2) :
    machComp q w u ^ 2 + machComp q w v ^ 2 = properMach q w ^ 2 := by
  rw [machComp_def, machComp_def, properMach_def, div_pow, div_pow, div_pow, ← add_div]
  congr 1; linear_combination lorentzFactor q ^ 2 * huv

/-- Sine of the Mach angle equals `M⁻¹` for `M ≥ 1`. -/
theorem sin_machAngle {M : ℝ} (hM : 1 ≤ M) : Real.sin (machAngle M) = M⁻¹ :=
  Real.sin_arcsin (by linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ M by linarith)])
    (inv_le_one_of_one_le₀ hM)

/-- Cosine of the Mach angle satisfies `cos ω = √(M^2 - 1) / M` for `M ≥ 1`. -/
theorem cos_machAngle {M : ℝ} (hM : 1 ≤ M) :
    Real.cos (machAngle M) = Real.sqrt (M ^ 2 - 1) / M := by
  have hMpos : 0 < M := by linarith
  have hdiv : Real.sqrt (M ^ 2 - 1) / M = Real.sqrt ((M ^ 2 - 1) / M ^ 2) := by
    rw [Real.sqrt_div (by nlinarith), Real.sqrt_sq hMpos.le]
  rw [machAngle_def, Real.cos_arcsin, hdiv]; congr 1; field_simp [ne_of_gt hMpos]

/-- For supersonic Mach numbers `M > 1`, the Mach angle lies strictly in `(0, π/2)`. -/
theorem machAngle_mem_Ioo {M : ℝ} (hM : 1 < M) : machAngle M ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arcsin_pos.mpr (inv_pos.mpr (by linarith)),
    Real.arcsin_lt_pi_div_two.mpr (inv_lt_one_of_one_lt₀ hM)⟩

/-- For supersonic Mach numbers `M > 1`, `cos ω > 0`. -/
theorem cos_machAngle_pos {M : ℝ} (hM : 1 < M) : 0 < Real.cos (machAngle M) := by
  rw [cos_machAngle hM.le]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)

/-- For supersonic Mach numbers `M > 1`, `sin (2 ω) > 0`. -/
theorem sin_two_mul_machAngle_pos {M : ℝ} (hM : 1 < M) : 0 < Real.sin (2 * machAngle M) := by
  rw [Real.sin_two_mul]
  exact mul_pos (mul_pos two_pos (by rw [sin_machAngle hM.le]; positivity)) (cos_machAngle_pos hM)

private lemma mach_denom_eq (M θ : ℝ) (hM : 1 ≤ M) :
    (M * Real.cos θ) ^ 2 - 1 =
      M ^ 2 * (Real.cos (θ + machAngle M) * Real.cos (θ - machAngle M)) := by
  have hc : Real.cos (θ + machAngle M) * Real.cos (θ - machAngle M) =
      Real.cos θ ^ 2 - Real.sin (machAngle M) ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]
    linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq (machAngle M) -
      Real.sin (machAngle M) ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [hc, sin_machAngle hM]; field_simp [show M ≠ 0 by linarith]

private lemma charEigenvalue_eq_tan_aux {M₁ M₂ M θ : ℝ} (s : ℝ) (hs : s ^ 2 = 1) (hM : 1 < M)
    (hM₁ : M₁ = M * Real.cos θ) (hM₂ : M₂ = M * Real.sin θ) (hM₁_sq : M₁ ^ 2 ≠ 1) :
    (M₁ * M₂ + s * Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1)) / (M₁ ^ 2 - 1) =
      Real.tan (θ + s * machAngle M) := by
  have hMne : M ≠ 0 := by linarith
  have hsum : M₁ ^ 2 + M₂ ^ 2 = M ^ 2 := by
    rw [hM₁, hM₂]; linear_combination M ^ 2 * Real.sin_sq_add_cos_sq θ
  have hden : M₁ ^ 2 - 1 = M ^ 2 * (Real.cos (θ + machAngle M) * Real.cos (θ - machAngle M)) :=
    hM₁ ▸ mach_denom_eq M θ hM.le
  have hden_ne : M₁ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hM₁_sq
  have hcos_p : Real.cos (θ + machAngle M) ≠ 0 := fun h ↦ hden_ne (by rw [hden, h]; ring)
  have hcos_m : Real.cos (θ - machAngle M) ≠ 0 := fun h ↦ hden_ne (by rw [hden, h]; ring)
  have htrig : Real.sin (θ + s * machAngle M) * Real.cos (θ - s * machAngle M) =
      Real.sin θ * Real.cos θ + s * (Real.sin (machAngle M) * Real.cos (machAngle M)) := by
    have hsin_s : Real.sin (s * machAngle M) = s * Real.sin (machAngle M) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    have hcos_s : Real.cos (s * machAngle M) = Real.cos (machAngle M) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    rw [Real.sin_add, Real.cos_sub, hsin_s, hcos_s]
    linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq (machAngle M) +
      s * Real.sin (machAngle M) * Real.cos (machAngle M) * Real.sin_sq_add_cos_sq θ +
      Real.sin θ * Real.cos θ * Real.sin (machAngle M) ^ 2 * hs
  have hnum : M₁ * M₂ + s * Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1) =
      M ^ 2 * (Real.sin (θ + s * machAngle M) * Real.cos (θ - s * machAngle M)) := by
    rw [hsum, htrig, sin_machAngle hM.le, cos_machAngle hM.le, hM₁, hM₂]; field_simp [hMne]
  rw [hnum, hden, Real.tan_eq_sin_div_cos]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add] <;>
    field_simp [hMne, hcos_p, hcos_m]

/-- Positive characteristic eigenvalue equals `tan (θ + ω)` for `M > 1` and `M₁^2 ≠ 1`. -/
theorem charEigenvaluePlus_eq_tan {M₁ M₂ M θ : ℝ} (hM : 1 < M)
    (hM₁ : M₁ = M * Real.cos θ) (hM₂ : M₂ = M * Real.sin θ) (hM₁_sq : M₁ ^ 2 ≠ 1) :
    charEigenvaluePlus M₁ M₂ = Real.tan (θ + machAngle M) := by
  simpa [charEigenvaluePlus_def] using
    charEigenvalue_eq_tan_aux 1 (by norm_num) hM hM₁ hM₂ hM₁_sq

/-- Negative characteristic eigenvalue equals `tan (θ - ω)` for `M > 1` and `M₁^2 ≠ 1`. -/
theorem charEigenvalueMinus_eq_tan {M₁ M₂ M θ : ℝ} (hM : 1 < M)
    (hM₁ : M₁ = M * Real.cos θ) (hM₂ : M₂ = M * Real.sin θ) (hM₁_sq : M₁ ^ 2 ≠ 1) :
    charEigenvalueMinus M₁ M₂ = Real.tan (θ - machAngle M) := by
  simpa [charEigenvalueMinus_def, sub_eq_add_neg] using
    charEigenvalue_eq_tan_aux (-1) (by norm_num) hM hM₁ hM₂ hM₁_sq

/-- Equivalence of the quasilinear system with the characteristic equations
`∂_+ u + Λ_- ∂_+ v = 0` and `∂_- u + Λ_+ ∂_- v = 0` for supersonic states with `M₁^2 ≠ 1`. -/
theorem quasilinear_iff_characteristic_eqs {M₁ M₂ ux uy vx vy : ℝ}
    (hsup : 1 < M₁ ^ 2 + M₂ ^ 2) (hM₁ : M₁ ^ 2 ≠ 1) :
    ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy = 0 ∧ uy - vx = 0) ↔
      ((ux + charEigenvaluePlus M₁ M₂ * uy) +
          charEigenvalueMinus M₁ M₂ * (vx + charEigenvaluePlus M₁ M₂ * vy) = 0 ∧
        (ux + charEigenvalueMinus M₁ M₂ * uy) +
          charEigenvaluePlus M₁ M₂ * (vx + charEigenvalueMinus M₁ M₂ * vy) = 0) := by
  set s := Real.sqrt (M₁ ^ 2 + M₂ ^ 2 - 1); have hd_ne : M₁ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hM₁
  set Lp := charEigenvaluePlus M₁ M₂; set Lm := charEigenvalueMinus M₁ M₂
  have hsum : Lp + Lm = 2 * M₁ * M₂ / (M₁ ^ 2 - 1) := by
    dsimp only [Lp, Lm]; rw [charEigenvaluePlus_def, charEigenvalueMinus_def]
    field_simp [hd_ne]; ring
  have hdiff : Lp - Lm = 2 * s / (M₁ ^ 2 - 1) := by
    dsimp only [Lp, Lm]; rw [charEigenvaluePlus_def, charEigenvalueMinus_def]
    field_simp [hd_ne]; ring
  have hprod : Lp * Lm = (M₂ ^ 2 - 1) / (M₁ ^ 2 - 1) := by
    dsimp only [Lp, Lm]; rw [charEigenvaluePlus_def, charEigenvalueMinus_def]
    field_simp [hd_ne]
    linear_combination -(Real.sq_sqrt (show 0 ≤ M₁ ^ 2 + M₂ ^ 2 - 1 by linarith))
  have hdiff_ne : Lp - Lm ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero
      (mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))) hd_ne
  set E₁ := (ux + Lp * uy) + Lm * (vx + Lp * vy); set E₂ := (ux + Lm * uy) + Lp * (vx + Lm * vy)
  have hadd : E₁ + E₂ =
      2 * ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy) / (M₁ ^ 2 - 1) := by
    have he : E₁ + E₂ = 2 * ux + (Lp + Lm) * (vx + uy) + 2 * (Lp * Lm) * vy := by
      dsimp only [E₁, E₂]; ring
    rw [he, hsum, hprod]; field_simp [hd_ne]
  have hsub : E₁ - E₂ = (Lp - Lm) * (uy - vx) := by dsimp only [E₁, E₂]; ring
  constructor
  · rintro ⟨hq, hirr⟩
    have h1 : E₁ + E₂ = 0 := by rw [hadd, hq]; simp
    have h2 : E₁ - E₂ = 0 := by rw [hsub, hirr, mul_zero]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hq0 : 2 * ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy) / (M₁ ^ 2 - 1) =
        0 := by linear_combination -hadd + h1 + h2
    exact ⟨by linarith [(div_eq_zero_iff.mp hq0).resolve_right hd_ne],
      (mul_eq_zero.mp (by linear_combination -hsub + h1 - h2)).resolve_left hdiff_ne⟩

/-- Equivalence of the quasilinear system with the normalized characteristic directional
derivative equations for any supersonic Mach number `M > 1` (without requiring `M₁^2 ≠ 1`). -/
theorem quasilinear_iff_normalized_char_eqs {M θ ux uy vx vy : ℝ} (hM : 1 < M) :
    let M₁ := M * Real.cos θ; let M₂ := M * Real.sin θ
    let α := θ + machAngle M; let β := θ - machAngle M
    ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy = 0 ∧ uy - vx = 0) ↔
      (Real.cos β * (Real.cos α * ux + Real.sin α * uy) +
          Real.sin β * (Real.cos α * vx + Real.sin α * vy) = 0 ∧
        Real.cos α * (Real.cos β * ux + Real.sin β * uy) +
          Real.sin α * (Real.cos β * vx + Real.sin β * vy) = 0) := by
  intro M₁ M₂ α β
  set E₁ := Real.cos β * (Real.cos α * ux + Real.sin α * uy) +
    Real.sin β * (Real.cos α * vx + Real.sin α * vy)
  set E₂ := Real.cos α * (Real.cos β * ux + Real.sin β * uy) +
    Real.sin α * (Real.cos β * vx + Real.sin β * vy)
  have hMne : M ≠ 0 := by linarith
  have hdiff : E₁ - E₂ = Real.sin (2 * machAngle M) * (uy - vx) := by
    have ht : Real.sin α * Real.cos β - Real.cos α * Real.sin β = Real.sin (2 * machAngle M) := by
      rw [← Real.sin_sub]; congr 1; dsimp only [α, β]; ring
    dsimp only [E₁, E₂]; linear_combination (uy - vx) * ht
  have hsum : M ^ 2 * (E₁ + E₂) =
      2 * ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy) := by
    have hc : M ^ 2 * (Real.cos α * Real.cos β) = M₁ ^ 2 - 1 := (mach_denom_eq M θ hM.le).symm
    have hs : M ^ 2 * (Real.sin α * Real.sin β) = M₂ ^ 2 - 1 := by
      have hss : Real.sin α * Real.sin β = Real.sin θ ^ 2 - Real.sin (machAngle M) ^ 2 := by
        dsimp only [α, β]; rw [Real.sin_add, Real.sin_sub]
        linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq (machAngle M) -
          Real.sin (machAngle M) ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [hss, sin_machAngle hM.le]; dsimp only [M₂]; field_simp [hMne]
    have hsc : Real.sin α * Real.cos β + Real.cos α * Real.sin β =
        2 * Real.sin θ * Real.cos θ := by
      rw [← Real.sin_add, show α + β = 2 * θ by dsimp only [α, β]; ring, Real.sin_two_mul]
    dsimp only [E₁, E₂]; linear_combination 2 * ux * hc + (vx + uy) * (M ^ 2 * hsc) + 2 * vy * hs
  constructor
  · rintro ⟨hq, hirr⟩
    have h1 : E₁ - E₂ = 0 := by rw [hdiff, hirr, mul_zero]
    have h2 : E₁ + E₂ = 0 :=
      (mul_eq_zero.mp (by rw [hsum, hq, mul_zero])).resolve_left (pow_ne_zero 2 hMne)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [show 2 * ((M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) +
        (M₂ ^ 2 - 1) * vy) = 0 by linear_combination -hsum + M ^ 2 * (h1 + h2)],
      (mul_eq_zero.mp (by linear_combination -hdiff + h1 - h2)).resolve_left
        (ne_of_gt (sin_two_mul_machAngle_pos hM))⟩

/-! ### 2. Normalized Directional Derivatives and Commutator Identity -/

/-- Normalized directional derivative `cos (φ p) * ∂_x F p + sin (φ p) * ∂_y F p`. -/
def dirDeriv (φ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos (φ p) * partialFst F p + Real.sin (φ p) * partialSnd F p
/-- Positive characteristic directional derivative `∂̄_+ = cos(θ + ω) ∂_x + sin(θ + ω) ∂_y`. -/
def dirDerivPlus (θ ω : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dirDeriv (fun q ↦ θ q + ω q) F p
/-- Negative characteristic directional derivative `∂̄_- = cos(θ - ω) ∂_x + sin(θ - ω) ∂_y`. -/
def dirDerivMinus (θ ω : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dirDeriv (fun q ↦ θ q - ω q) F p
/-- Streamline directional derivative `∂̄_0 = cos θ ∂_x + sin θ ∂_y`. -/
def dirDerivStream (θ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dirDeriv θ F p
/-- Stream-normal directional derivative `∂̄_⊥ = cos(θ + π/2) ∂_x + sin(θ + π/2) ∂_y`. -/
def dirDerivNormal (θ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dirDeriv (fun q ↦ θ q + Real.pi / 2) F p

theorem dirDeriv_def (φ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDeriv φ F p = Real.cos (φ p) * partialFst F p + Real.sin (φ p) * partialSnd F p := by rfl
theorem dirDerivPlus_def (θ ω F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivPlus θ ω F p = dirDeriv (fun q ↦ θ q + ω q) F p := by rfl
theorem dirDerivMinus_def (θ ω F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivMinus θ ω F p = dirDeriv (fun q ↦ θ q - ω q) F p := by rfl
theorem dirDerivStream_def (θ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivStream θ F p = dirDeriv θ F p := by rfl
theorem dirDerivNormal_def (θ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivNormal θ F p = dirDeriv (fun q ↦ θ q + Real.pi / 2) F p := by rfl

/-- Explicit coordinate formula `∂̄_⊥ F = -sin θ ∂_x F + cos θ ∂_y F`. -/
theorem dirDerivNormal_eq (θ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivNormal θ F p =
      -Real.sin (θ p) * partialFst F p + Real.cos (θ p) * partialSnd F p := by
  rw [dirDerivNormal_def, dirDeriv_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

@[simp] theorem dirDeriv_const (φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    dirDeriv φ (fun _ ↦ c) p = 0 := by simp [dirDeriv_def]
@[simp] theorem dirDeriv_neg (φ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDeriv φ (fun q ↦ -F q) p = -dirDeriv φ F p := by simp [dirDeriv_def]; ring
@[simp] theorem dirDeriv_const_mul (φ : ℝ × ℝ → ℝ) (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDeriv φ (fun q ↦ c * F q) p = c * dirDeriv φ F p := by
  have h1 : partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
    simpa [smul_eq_mul] using partialFst_const_smul c F p
  have h2 : partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
    simpa [smul_eq_mul] using partialSnd_const_smul c F p
  rw [dirDeriv_def, dirDeriv_def, h1, h2]; ring

/-- Congruence of `dirDeriv` for functions agreeing on an open domain `Ω`. -/
theorem dirDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F G : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) : dirDeriv φ F p = dirDeriv φ G p := by
  rw [dirDeriv_def, dirDeriv_def, partialFst_congrOn hΩ hp h, partialSnd_congrOn hΩ hp h]

/-- Additivity of `dirDeriv` for `C¹` functions on an open set. -/
theorem dirDeriv_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDeriv φ (fun q ↦ F q + G q) p = dirDeriv φ F p + dirDeriv φ G p := by
  rw [dirDeriv_def, dirDeriv_def, dirDeriv_def, hF.partialFst_add hG hΩ hp,
    hF.partialSnd_add hG hΩ hp]; ring

/-- Subtractivity of `dirDeriv` for `C¹` functions on an open set. -/
theorem dirDeriv_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDeriv φ (fun q ↦ F q - G q) p = dirDeriv φ F p - dirDeriv φ G p := by
  rw [dirDeriv_def, dirDeriv_def, dirDeriv_def, hF.partialFst_sub hG hΩ hp,
    hF.partialSnd_sub hG hΩ hp]; ring

/-- Product rule for `dirDeriv` of `C¹` functions on an open set. -/
theorem dirDeriv_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDeriv φ (fun q ↦ F q * G q) p = dirDeriv φ F p * G p + F p * dirDeriv φ G p := by
  rw [dirDeriv_def, dirDeriv_def, dirDeriv_def, hF.partialFst_mul hG hΩ hp,
    hF.partialSnd_mul hG hΩ hp]; ring

/-- Scalar-multiplication rule for `dirDeriv` of `C¹` functions on an open set. -/
theorem dirDeriv_smul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ c F : ℝ × ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDeriv φ (fun q ↦ c q • F q) p = dirDeriv φ c p * F p + c p * dirDeriv φ F p := by
  simpa [smul_eq_mul] using dirDeriv_mul hΩ hc hF hp

/-- Chain rule for `dirDeriv` of a scalar post-composition `g ∘ F` on an open set. -/
theorem dirDeriv_comp_scalar {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hg : DifferentiableAt ℝ g (F p)) :
    dirDeriv φ (fun q ↦ g (F q)) p = deriv g (F p) * dirDeriv φ F p := by
  rw [dirDeriv_def, dirDeriv_def,
    partialFst_comp_scalar hg (hF.differentiableAt_fst hΩ le_rfl hp),
    partialSnd_comp_scalar hg (hF.differentiableAt_snd hΩ le_rfl hp)]; ring

/-- Chain rule for `dirDeriv` given an explicit `HasDerivAt` for the outer scalar map `g`. -/
theorem dirDeriv_comp_hasDerivAt {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ F : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} {g' : ℝ} (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hg : HasDerivAt g g' (F p)) : dirDeriv φ (fun q ↦ g (F q)) p = g' * dirDeriv φ F p := by
  rw [dirDeriv_comp_scalar hΩ hF hp hg.differentiableAt, hg.deriv]

/-- Smoothness of `dirDeriv φ F` on an open set `Ω`. -/
theorem contDiffOn_dirDeriv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ F : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ n φ Ω) (hF : ContDiffOn ℝ (n + 1) F Ω) :
    ContDiffOn ℝ n (dirDeriv φ F) Ω :=
  ((Real.contDiff_cos.comp_contDiffOn hφ).mul (hF.partialFst hΩ)).add
    ((Real.contDiff_sin.comp_contDiffOn hφ).mul (hF.partialSnd hΩ))

/-- Smoothness of `dirDerivPlus θ ω F` on an open set `Ω`. -/
theorem contDiffOn_dirDerivPlus {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {θ ω F : ℝ × ℝ → ℝ} (hθ : ContDiffOn ℝ n θ Ω) (hω : ContDiffOn ℝ n ω Ω)
    (hF : ContDiffOn ℝ (n + 1) F Ω) : ContDiffOn ℝ n (dirDerivPlus θ ω F) Ω :=
  contDiffOn_dirDeriv hΩ (hθ.add hω) hF

/-- Smoothness of `dirDerivMinus θ ω F` on an open set `Ω`. -/
theorem contDiffOn_dirDerivMinus {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {θ ω F : ℝ × ℝ → ℝ} (hθ : ContDiffOn ℝ n θ Ω) (hω : ContDiffOn ℝ n ω Ω)
    (hF : ContDiffOn ℝ (n + 1) F Ω) : ContDiffOn ℝ n (dirDerivMinus θ ω F) Ω :=
  contDiffOn_dirDeriv hΩ (hθ.sub hω) hF

/-- Sum of characteristic directional derivatives: `∂̄_+ F + ∂̄_- F = 2 cos ω ∂̄_0 F`. -/
theorem dirDerivPlus_add_dirDerivMinus (θ ω F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivPlus θ ω F p + dirDerivMinus θ ω F p = 2 * Real.cos (ω p) * dirDerivStream θ F p := by
  rw [dirDerivPlus_def, dirDerivMinus_def, dirDerivStream_def, dirDeriv_def, dirDeriv_def,
    dirDeriv_def, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring

/-- Difference of characteristic directional derivatives: `∂̄_+ F - ∂̄_- F = 2 sin ω ∂̄_⊥ F`. -/
theorem dirDerivPlus_sub_dirDerivMinus (θ ω F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDerivPlus θ ω F p - dirDerivMinus θ ω F p = 2 * Real.sin (ω p) * dirDerivNormal θ F p := by
  rw [dirDerivPlus_def, dirDerivMinus_def, dirDerivNormal_eq, dirDeriv_def, dirDeriv_def,
    Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring

/-- Expressing `∂_x F` in terms of `∂̄_+ F` and `∂̄_- F` when `sin (2 ω) ≠ 0`. -/
theorem partialFst_eq_dirDeriv {θ ω F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hsin : Real.sin (2 * ω p) ≠ 0) :
    partialFst F p = -(Real.sin (θ p - ω p) * dirDerivPlus θ ω F p -
      Real.sin (θ p + ω p) * dirDerivMinus θ ω F p) / Real.sin (2 * ω p) := by
  have ht : Real.sin (θ p + ω p) * Real.cos (θ p - ω p) -
      Real.cos (θ p + ω p) * Real.sin (θ p - ω p) = Real.sin (2 * ω p) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [eq_div_iff hsin, dirDerivPlus_def, dirDerivMinus_def, dirDeriv_def, dirDeriv_def]
  linear_combination -partialFst F p * ht

/-- Expressing `∂_y F` in terms of `∂̄_+ F` and `∂̄_- F` when `sin (2 ω) ≠ 0`. -/
theorem partialSnd_eq_dirDeriv {θ ω F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hsin : Real.sin (2 * ω p) ≠ 0) :
    partialSnd F p = (Real.cos (θ p - ω p) * dirDerivPlus θ ω F p -
      Real.cos (θ p + ω p) * dirDerivMinus θ ω F p) / Real.sin (2 * ω p) := by
  have ht : Real.sin (θ p + ω p) * Real.cos (θ p - ω p) -
      Real.cos (θ p + ω p) * Real.sin (θ p - ω p) = Real.sin (2 * ω p) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [eq_div_iff hsin, dirDerivPlus_def, dirDerivMinus_def, dirDeriv_def, dirDeriv_def]
  linear_combination -partialSnd F p * ht

/-- Expressing `∂̄_0 F` in terms of `∂̄_+ F` and `∂̄_- F` when `cos ω ≠ 0`. -/
theorem dirDerivStream_eq_dirDeriv {θ ω F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hcos : Real.cos (ω p) ≠ 0) :
    dirDerivStream θ F p =
      (dirDerivPlus θ ω F p + dirDerivMinus θ ω F p) / (2 * Real.cos (ω p)) := by
  rw [dirDerivPlus_add_dirDerivMinus]; field_simp [hcos]

/-- Expressing `∂̄_⊥ F` in terms of `∂̄_+ F` and `∂̄_- F` when `sin ω ≠ 0`. -/
theorem dirDerivNormal_eq_dirDeriv {θ ω F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hsin : Real.sin (ω p) ≠ 0) :
    dirDerivNormal θ F p =
      (dirDerivPlus θ ω F p - dirDerivMinus θ ω F p) / (2 * Real.sin (ω p)) := by
  rw [dirDerivPlus_sub_dirDerivMinus]; field_simp [hsin]

private lemma dirDeriv_dirDeriv_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {γ₁ γ₂ F : ℝ × ℝ → ℝ}
    (hγ₁ : ContDiffOn ℝ 1 γ₁ Ω) (hF : ContDiffOn ℝ 2 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDeriv γ₂ (dirDeriv γ₁ F) p =
      (-Real.sin (γ₁ p) * partialFst F p + Real.cos (γ₁ p) * partialSnd F p) * dirDeriv γ₂ γ₁ p +
        Real.cos (γ₁ p) * dirDeriv γ₂ (partialFst F) p +
        Real.sin (γ₁ p) * dirDeriv γ₂ (partialSnd F) p := by
  have hFx := hF.partialFst (n := 1) hΩ; have hFy := hF.partialSnd (n := 1) hΩ
  have hc : ContDiffOn ℝ 1 (fun q ↦ Real.cos (γ₁ q)) Ω := Real.contDiff_cos.comp_contDiffOn hγ₁
  have hs : ContDiffOn ℝ 1 (fun q ↦ Real.sin (γ₁ q)) Ω := Real.contDiff_sin.comp_contDiffOn hγ₁
  change dirDeriv γ₂ (fun q ↦ Real.cos (γ₁ q) * partialFst F q +
    Real.sin (γ₁ q) * partialSnd F q) p = _
  rw [dirDeriv_add hΩ (hc.mul hFx) (hs.mul hFy) hp, dirDeriv_mul hΩ hc hFx hp,
    dirDeriv_mul hΩ hs hFy hp, dirDeriv_comp_hasDerivAt hΩ hγ₁ hp (Real.hasDerivAt_cos (γ₁ p)),
    dirDeriv_comp_hasDerivAt hΩ hγ₁ hp (Real.hasDerivAt_sin (γ₁ p))]; ring

/-- Commutator identity for `∂̄_- ∂̄_+ - ∂̄_+ ∂̄_-` applied to any `C²` function `F` on open `Ω`
with `C¹` angle fields `θ, ω` and `sin (2 ω p) ≠ 0`. -/
theorem dirDeriv_commutator {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {θ ω F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hθ : ContDiffOn ℝ 1 θ Ω) (hω : ContDiffOn ℝ 1 ω Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hsin : Real.sin (2 * ω p) ≠ 0) :
    dirDerivMinus θ ω (dirDerivPlus θ ω F) p - dirDerivPlus θ ω (dirDerivMinus θ ω F) p =
      ((Real.cos (2 * ω p) * dirDerivMinus θ ω (fun q ↦ θ q + ω q) p -
          dirDerivPlus θ ω (fun q ↦ θ q - ω q) p) * dirDerivPlus θ ω F p -
        (dirDerivMinus θ ω (fun q ↦ θ q + ω q) p -
          Real.cos (2 * ω p) * dirDerivPlus θ ω (fun q ↦ θ q - ω q) p) *
          dirDerivMinus θ ω F p) / Real.sin (2 * ω p) := by
  set α := fun q ↦ θ q + ω q; set β := fun q ↦ θ q - ω q
  have h1 := dirDeriv_dirDeriv_eq hΩ (γ₂ := β) (hθ.add hω) hF hp
  have h2 := dirDeriv_dirDeriv_eq hΩ (γ₂ := α) (hθ.sub hω) hF hp
  have hcancel : (Real.cos (θ p + ω p) * dirDeriv β (partialFst F) p +
        Real.sin (θ p + ω p) * dirDeriv β (partialSnd F) p) -
      (Real.cos (θ p - ω p) * dirDeriv α (partialFst F) p +
        Real.sin (θ p - ω p) * dirDeriv α (partialSnd F) p) = 0 := by
    rw [dirDeriv_def, dirDeriv_def, dirDeriv_def, dirDeriv_def,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hF hp]; dsimp only [α, β]; ring
  have hc2 : Real.cos (θ p + ω p) * Real.cos (θ p - ω p) +
      Real.sin (θ p + ω p) * Real.sin (θ p - ω p) = Real.cos (2 * ω p) := by
    rw [← Real.cos_sub]; congr 1; ring
  have hα_p : Real.sin (2 * ω p) *
      (-Real.sin (θ p + ω p) * partialFst F p + Real.cos (θ p + ω p) * partialSnd F p) =
      Real.cos (2 * ω p) * dirDerivPlus θ ω F p - dirDerivMinus θ ω F p := by
    rw [partialFst_eq_dirDeriv (θ := θ) hsin, partialSnd_eq_dirDeriv (θ := θ) hsin]
    field_simp [hsin]
    linear_combination dirDerivPlus θ ω F p * hc2 -
      dirDerivMinus θ ω F p * Real.cos_sq_add_sin_sq (θ p + ω p)
  have hβ_p : Real.sin (2 * ω p) *
      (-Real.sin (θ p - ω p) * partialFst F p + Real.cos (θ p - ω p) * partialSnd F p) =
      dirDerivPlus θ ω F p - Real.cos (2 * ω p) * dirDerivMinus θ ω F p := by
    rw [partialFst_eq_dirDeriv (θ := θ) hsin, partialSnd_eq_dirDeriv (θ := θ) hsin]
    field_simp [hsin]
    linear_combination dirDerivPlus θ ω F p * Real.cos_sq_add_sin_sq (θ p - ω p) -
      dirDerivMinus θ ω F p * hc2
  have hraw : dirDerivMinus θ ω (dirDerivPlus θ ω F) p -
      dirDerivPlus θ ω (dirDerivMinus θ ω F) p =
      (-Real.sin (θ p + ω p) * partialFst F p + Real.cos (θ p + ω p) * partialSnd F p) *
          dirDerivMinus θ ω α p -
        (-Real.sin (θ p - ω p) * partialFst F p + Real.cos (θ p - ω p) * partialSnd F p) *
          dirDerivPlus θ ω β p := by
    change dirDeriv β (dirDeriv α F) p - dirDeriv α (dirDeriv β F) p =
      (-Real.sin (θ p + ω p) * partialFst F p + Real.cos (θ p + ω p) * partialSnd F p) *
          dirDeriv β α p -
        (-Real.sin (θ p - ω p) * partialFst F p + Real.cos (θ p - ω p) * partialSnd F p) *
          dirDeriv α β p
    linear_combination h1 - h2 + hcancel
  rw [hraw, eq_div_iff hsin]
  linear_combination dirDerivMinus θ ω α p * hα_p - dirDerivPlus θ ω β p * hβ_p

end Papers.arxiv_2306_13974
