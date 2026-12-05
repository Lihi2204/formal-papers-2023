module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Vannucci, "Elastic bounds for
   anisotropic layers", arXiv:2309.04512 (v1), https://arxiv.org/abs/2309.04512, DOI:
   https://doi.org/10.1098/rspa.2023.0662. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04512.TechnicalBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for Planar Anisotropic Layers with Material Symmetries

Formalizes Section 4 (Eqs. (36)–(64)) of Paolo Vannucci, *Elastic bounds for anisotropic layers*
(`arXiv:2309.04512v1`), together with complete non-vacuity witnesses for every symmetry class and
explicit counterexamples for the Section 1 and Section 2 source discrepancies:

- **Isotropy** (`r₀ = R₀ = r₁ = R₁ = 0`, Eqs. (36)–(42)): polar bounds `t₀ > 0, t₁ > 0`,
  Cartesian bounds `S₁₁ - S₁₂ > 0, S₁₁ + S₁₂ > 0`, technical bounds `E > 0, -1 < ν < 1`,
  and planar Lamé bounds `λ + μ > 0, μ > 0`.
- **Ordinary orthotropy** (`φ₀ - φ₁ = k (π / 4)` for `k ∈ {0, 1}`, Eqs. (43)–(45)): polar
  invariance of the general bounds and simplified principal-axis bounds `E₁ > 0, E₂ > 0, G₁₂ > 0,
  E₁ + E₂(1 + 2ν₁₂) > 0, E₁ - E₂ν₁₂² > 0`.
- **Square symmetry** (`r₁ = R₁ = 0`, Eqs. (46)–(51)): polar reduction `t₀ - r₀ > 0, t₁ > 0`,
  Cartesian bounds `S₁₁ - S₁₂ + S₆₆ > 0, S₆₆(S₁₁ - S₁₂) > 2 S₁₆², S₁₁ + S₁₂ > 0`, general-frame
  technical bounds `E₁ > 0, G₁₂ > 0, E₁ + 2G₁₂(1 + ν₁₂) > 0, E₁(1 + ν₁₂) - 2G₁₂η₁₂,₁² > 0,
  1 - ν₁₂ > 0`, and symmetry-frame reduction `E₁ > 0, G₁₂ > 0, -1 < ν₁₂ < 1`.
- **`R₀`-orthotropy** (`R₀ = 0` on stiffness `[C]`, Eqs. (52)–(56)): exact inversion identities
  `r₀ = r₁² / t₁` and `k = 0` (`cos 4(φ₀ - φ₁) = 1`), polar two-bound reduction `t₀ - r₁²/t₁ > 0`
  and `t₁(t₀ + r₁²/t₁) - 2r₁² > 0`, two-inequality Cartesian characterization, and technical bounds.
- **`r₀`-orthotropy** (`r₀ = 0` on compliance `[S]`, Eqs. (57)–(64)): polar bounds
  `t₀ > 0, t₀ t₁ - 2 r₁² > 0`, Cartesian bounds `S₆₆ > 0, 4S₆₆(S₆₆ + 2S₁₂) - (S₁₁ - S₂₂)² -
  8S₁₆² > 0`, general-frame technical bounds, and principal-axis reduction
  `E₂ > 0, G₁₂ > 0, E₁ > G₁₂(1 + ν₁₂)²`.
- **Non-vacuity witnesses and errata counterexamples**: positive-definite instances for isotropic,
  orthotropic, square-symmetric, `R₀`-orthotropic, and `r₀`-orthotropic compliance matrices;
  counterexamples for Eq. (6) (unweighted 3D Poisson sum `ν₁₂ + ν₂₃ + ν₃₁ < 3/2`) and Eq. (10)
  line 6 (factor-of-2 typo in `tan 2Φ₁`).

## Source correspondence

- `article.tex`, Section 4 (Eqs. (36)–(64)), plus counterexamples for Section 1 Eq. (6) and
  Section 2 Eq. (10) line 6.

## Formalization Notes

- No errata inside Section 4 equations themselves; counterexamples for Section 1 Eq. (6) and
  Section 2 Eq. (10) line 6 are proved in `eq6_lekhnitskii_counterexample` and
  `eq10_tan2Phi1_counterexample`.
-/

public section

namespace Papers.arxiv_2309_04512

open Matrix Elasticity

/-! ### Isotropy (Eqs. (36)–(42)) -/

section IsotropicBounds

/-- Planar isotropy (`r₀ = 0`): polar positive definiteness reduces to `t₀ > 0 ∧ t₁ > 0`
(Eqs. (36)–(38)). -/
theorem posDef_isotropicPolar_iff (t0 t1 φ0 φ1 θ : ℝ) :
    (polarElasticMatrix t0 t1 0 0 φ0 φ1 θ).PosDef ↔ 0 < t0 ∧ 0 < t1 := by
  rw [posDef_polarElasticMatrix_iff le_rfl]
  constructor
  · rintro ⟨h1, h2⟩
    have ht0 : 0 < t0 := by linarith
    have ht0_sq : 0 < t0 ^ 2 := sq_pos_of_pos ht0
    have hprod : 0 < t1 * t0 ^ 2 := by linarith
    exact ⟨ht0, (pos_iff_pos_of_mul_pos hprod).mpr ht0_sq⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨by linarith, ?_⟩
    have hpow : 0 < t1 * t0 ^ 2 := mul_pos ht1 (sq_pos_of_pos ht0)
    linarith

/-- Isotropic Cartesian compliance bounds (Eqs. (37)–(39)): for `S = polarElasticMatrix t0 t1 0 0
φ0 φ1 θ`, `S.PosDef ↔ S₁₁ - S₁₂ > 0 ∧ S₁₁ + S₁₂ > 0`, and `t₀ = (S₁₁ - S₁₂)/2`, `t₁ = (S₁₁ +
S₁₂)/4` (repairing the denominator-4 typo for `t₀` in Eq. (38) of `article.tex`). -/
theorem posDef_isotropicCartesian_iff (t0 t1 φ0 φ1 θ : ℝ) :
    let S := polarElasticMatrix t0 t1 0 0 φ0 φ1 θ
    (S.PosDef ↔ 0 < S 0 0 - S 0 1 ∧ 0 < S 0 0 + S 0 1) ∧
      t0 = (S 0 0 - S 0 1) / 2 ∧ t1 = (S 0 0 + S 0 1) / 4 := by
  dsimp only
  have h1 : polarElasticMatrix t0 t1 0 0 φ0 φ1 θ 0 0 -
      polarElasticMatrix t0 t1 0 0 φ0 φ1 θ 0 1 = 2 * t0 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01]; ring
  have h2 : polarElasticMatrix t0 t1 0 0 φ0 φ1 θ 0 0 +
      polarElasticMatrix t0 t1 0 0 φ0 φ1 θ 0 1 = 4 * t1 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01]; ring
  refine ⟨?_, by rw [h1]; ring, by rw [h2]; ring⟩
  rw [posDef_isotropicPolar_iff, h1, h2]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Isotropic technical-constant bounds (Eqs. (40)–(41)): when `E₁ = E₂ = E`, `G = E / (2(1 + ν))`,
and `η₁₂,₁ = η₁₂,₂ = 0`, positive definiteness of `[S]` is equivalent to `E > 0 ∧ -1 < ν ∧ ν < 1`,
as well as the five explicit conditions of Eq. (40). -/
theorem posDef_isotropicTechnical_iff {E G nu : ℝ} (hG : G = E / (2 * (1 + nu)))
    (hdenom : 1 + nu ≠ 0) :
    (kelvinComplianceOfTechnical E E G nu 0 0).PosDef ↔ 0 < E ∧ -1 < nu ∧ nu < 1 := by
  rw [posDef_technical_iff_practical_bounds]
  constructor
  · rintro ⟨hE, _, hGpos, h4, h5, h6⟩
    have h1pnu : 0 < 1 + nu := by
      have hG' : 0 < E / (2 * (1 + nu)) := hG ▸ hGpos
      have h2p : 0 < 2 * (1 + nu) := (div_pos_iff_of_pos_left hE).mp hG'
      linarith
    have h1mnu2 : 0 < E ^ 2 * (1 - nu ^ 2) := by
      have hid : E * (E - G * 0 ^ 2) - E * (E * nu ^ 2 + G * 0 * (0 + 2 * 0 * nu)) =
          E ^ 2 * (1 - nu ^ 2) := by ring
      linarith
    have h1mnu2' : 0 < 1 - nu ^ 2 :=
      (pos_iff_pos_of_mul_pos h1mnu2).mp (sq_pos_of_pos hE)
    have hnu_lt : nu < 1 := by
      have hfac : (1 - nu) * (1 + nu) = 1 - nu ^ 2 := by ring
      have hprod : 0 < (1 - nu) * (1 + nu) := by linarith
      have h1mnu : 0 < 1 - nu := (pos_iff_pos_of_mul_pos hprod).mpr h1pnu
      linarith
    exact ⟨hE, by linarith, hnu_lt⟩
  · rintro ⟨hE, hlo, hhi⟩
    have h1pnu : 0 < 1 + nu := by linarith
    have h1mnu : 0 < 1 - nu := by linarith
    have hGpos : 0 < G := by rw [hG]; positivity
    have h4id : E * E + G * (E + E * (1 + 2 * nu)) = 2 * E ^ 2 := by
      rw [hG]; field_simp [hdenom]; ring
    have h5id : E * E * (E + E * (1 + 2 * nu)) - G * (E * 0 - E * 0) ^ 2 =
        2 * E ^ 3 * (1 + nu) := by ring
    have h6id : E * (E - G * 0 ^ 2) - E * (E * nu ^ 2 + G * 0 * (0 + 2 * 0 * nu)) =
        E ^ 2 * (1 - nu) * (1 + nu) := by ring
    refine ⟨hE, hE, hGpos, ?_, ?_, ?_⟩
    · rw [h4id]; positivity
    · rw [h5id]; positivity
    · rw [h6id]; positivity

/-- Equivalence between planar Lamé parameter bounds `λ + μ > 0, μ > 0` and planar isotropic
technical bounds `E > 0, -1 < ν < 1` (Eqs. (41)–(42)). -/
theorem isotropic2D_lame_iff_technical {lam mu E nu : ℝ}
    (hE : E = 4 * mu * (lam + mu) / (lam + 2 * mu))
    (hnu : nu = lam / (lam + 2 * mu))
    (hdenom : lam + 2 * mu ≠ 0) :
    (0 < lam + mu ∧ 0 < mu) ↔ (0 < E ∧ -1 < nu ∧ nu < 1) := by
  constructor
  · rintro ⟨hsum, hmu⟩
    have hden : 0 < lam + 2 * mu := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hE]; positivity
    · rw [hnu, lt_div_iff₀ hden]; linarith
    · rw [hnu, div_lt_one hden]; linarith
  · rintro ⟨hEpos, hlo, hhi⟩
    have h1pnu : 1 + nu = 2 * (lam + mu) / (lam + 2 * mu) := by
      rw [hnu]; field_simp [hdenom]; ring
    have h1mnu : 1 - nu = 2 * mu / (lam + 2 * mu) := by
      rw [hnu]; field_simp [hdenom]; ring
    have hEmul : E = 2 * mu * (1 + nu) := by
      rw [hE, h1pnu]; field_simp [hdenom]; ring
    have hmu : 0 < mu := by
      have : 0 < 2 * mu * (1 + nu) := hEmul ▸ hEpos
      have : 0 < 1 + nu := by linarith
      nlinarith
    have hden_pos : 0 < lam + 2 * mu := by
      have h1mnu_pos : 0 < 2 * mu / (lam + 2 * mu) := h1mnu ▸ (by linarith : 0 < 1 - nu)
      exact (div_pos_iff_of_pos_left (by positivity : 0 < 2 * mu)).mp h1mnu_pos
    have hsum : 0 < lam + mu := by
      have h1pnu_pos : 0 < 2 * (lam + mu) / (lam + 2 * mu) := h1pnu ▸ (by linarith : 0 < 1 + nu)
      have h2sum : 0 < 2 * (lam + mu) := (div_pos_iff_of_pos_right hden_pos).mp h1pnu_pos
      linarith
    exact ⟨hsum, hmu⟩

end IsotropicBounds

/-! ### Ordinary Orthotropy (Eqs. (43)–(45)) -/

section OrdinaryOrthotropyBounds

/-- For ordinary orthotropy (`φ₀ - φ₁ = k (π / 4)` with `k ∈ Fin 2`), `r₀ cos 4(φ₀ - φ₁) =
(-1)^k r₀` (Eq. (44)), and positive definiteness in principal orthotropy axes (`η₁₂,₁ = η₁₂,₂ = 0`)
is equivalent to `E₁ > 0, E₂ > 0, G₁₂ > 0, E₁ + E₂(1 + 2 ν₁₂) > 0, E₂(E₁ - E₂ ν₁₂²) > 0`
(Eq. (45)). -/
theorem ordinary_orthotropy_cos_sign {φ0 φ1 : ℝ} (h : IsOrdinaryOrthotropicPolar φ0 φ1) (r0 : ℝ) :
    ∃ k : Fin 2, r0 * Real.cos (4 * (φ0 - φ1)) = (-1 : ℝ) ^ (k : ℕ) * r0 := by
  rw [isOrdinaryOrthotropicPolar_def] at h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  fin_cases k
  · simp [hk]
  · have hang : 4 * (φ0 - φ1) = Real.pi := by
      simp only [Nat.cast_one, one_mul] at hk
      linarith
    rw [hang, Real.cos_pi]
    simp

/-- Principal-axis ordinary orthotropic bounds (Eq. (45)): when `η₁₂,₁ = η₁₂,₂ = 0`, positive
definiteness of `kelvinComplianceOfTechnical` is equivalent to Eq. (45) (and note that
`E₁ + E₂(1 + 2ν₁₂) > 0` already follows from `E₂ > 0` and `E₁ - E₂ν₁₂² > 0`). -/
theorem posDef_orthotropicPrincipalTechnical_iff (E1 E2 G12 nu12 : ℝ) :
    (kelvinComplianceOfTechnical E1 E2 G12 nu12 0 0).PosDef ↔
      0 < E1 ∧ 0 < E2 ∧ 0 < G12 ∧
      0 < E1 + E2 * (1 + 2 * nu12) ∧ 0 < E2 * (E1 - E2 * nu12 ^ 2) := by
  rw [posDef_technical_iff_practical_bounds]
  constructor
  · rintro ⟨he1, he2, hg12, _, h5, h6⟩
    have h5' : 0 < E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) := by linarith
    have h6' : 0 < E2 * (E1 - E2 * nu12 ^ 2) := by linarith
    exact ⟨he1, he2, hg12, (pos_iff_pos_of_mul_pos h5').mp (mul_pos he1 he2), h6'⟩
  · rintro ⟨he1, he2, hg12, h4, h5⟩
    refine ⟨he1, he2, hg12, ?_, ?_, ?_⟩
    · positivity
    · have : 0 < E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) := mul_pos (mul_pos he1 he2) h4
      linarith
    · linarith

end OrdinaryOrthotropyBounds

/-! ### Square Symmetry (Eqs. (46)–(51)) -/

section SquareSymmetryBounds

/-- Polar bounds for square symmetry (`r₁ = 0`, Eqs. (46)–(47)): positive definiteness reduces to
`t₀ - r₀ > 0 ∧ t₁ > 0`. -/
theorem posDef_squareSymmetricPolar_iff {t0 t1 r0 φ0 φ1 θ : ℝ} (hr0 : 0 ≤ r0) :
    (polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ).PosDef ↔ 0 < t0 - r0 ∧ 0 < t1 := by
  rw [posDef_polarElasticMatrix_iff hr0]
  constructor
  · rintro ⟨h1, h2⟩
    have hsq : 0 < t0 ^ 2 - r0 ^ 2 := by
      have : t0 ^ 2 - r0 ^ 2 = (t0 - r0) * (t0 + r0) := by ring
      rw [this]; exact mul_pos h1 (by linarith)
    have hprod : 0 < t1 * (t0 ^ 2 - r0 ^ 2) := by linarith
    exact ⟨h1, (pos_iff_pos_of_mul_pos hprod).mpr hsq⟩
  · rintro ⟨h1, ht1⟩
    have hsq : 0 < t0 ^ 2 - r0 ^ 2 := by
      have : t0 ^ 2 - r0 ^ 2 = (t0 - r0) * (t0 + r0) := by ring
      rw [this]; exact mul_pos h1 (by linarith)
    refine ⟨h1, ?_⟩
    have hprod : 0 < t1 * (t0 ^ 2 - r0 ^ 2) := mul_pos ht1 hsq
    linarith

/-- Square-symmetric Cartesian compliance bounds (Eqs. (48)–(49)): for any square-symmetric
matrix `S = polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ`, `S₁₁ = S₂₂`, `S₂₆ = -S₁₆`, and
`S.PosDef ↔ S₁₁ - S₁₂ + S₆₆ > 0 ∧ S₆₆(S₁₁ - S₁₂) > 2 S₁₆² ∧ S₁₁ + S₁₂ > 0`. -/
theorem posDef_squareSymmetricCartesian_iff {t0 t1 r0 φ0 φ1 θ : ℝ} (hr0 : 0 ≤ r0) :
    let S := polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ
    S 0 0 = S 1 1 ∧ S 1 2 = -S 0 2 ∧
      (S.PosDef ↔
        0 < S 0 0 - S 0 1 + S 2 2 ∧
        2 * S 0 2 ^ 2 < S 2 2 * (S 0 0 - S 0 1) ∧
        0 < S 0 0 + S 0 1) := by
  dsimp only
  have h11 : polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 0 =
      polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 1 1 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_11]; ring
  have h26 : polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 1 2 =
      -polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 2 := by
    simp only [polarElasticMatrix_apply_12, polarElasticMatrix_apply_02]; ring
  refine ⟨h11, h26, ?_⟩
  rw [posDef_squareSymmetricPolar_iff hr0]
  have htrig : Real.cos (4 * (φ0 - θ)) ^ 2 + Real.sin (4 * (φ0 - θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb1 : polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 0 -
      polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 1 +
      polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 2 2 = 4 * t0 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_22]; ring
  have hb2 : polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 2 2 *
      (polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 0 -
        polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 1) -
      2 * polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 2 ^ 2 = 4 * (t0 ^ 2 - r0 ^ 2) := by
    simp only [polarElasticMatrix_apply_22, polarElasticMatrix_apply_00,
      polarElasticMatrix_apply_01, polarElasticMatrix_apply_02]
    set c := Real.cos (4 * (φ0 - θ))
    set s := Real.sin (4 * (φ0 - θ))
    calc
      2 * (t0 - r0 * c) * (t0 + 2 * t1 + r0 * c + 4 * 0 * Real.cos (2 * (φ1 - θ)) -
          (-t0 + 2 * t1 - r0 * c)) -
        2 * (Real.sqrt 2 * (r0 * s + 2 * 0 * Real.sin (2 * (φ1 - θ)))) ^ 2
        = 4 * (t0 ^ 2 - r0 ^ 2 * c ^ 2) - 2 * Real.sqrt 2 ^ 2 * r0 ^ 2 * s ^ 2 := by ring
      _ = 4 * (t0 ^ 2 - r0 ^ 2 * (c ^ 2 + s ^ 2)) := by rw [hsq]; ring
      _ = 4 * (t0 ^ 2 - r0 ^ 2) := by rw [htrig]; ring
  have hb3 : polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 0 +
      polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 1 = 4 * t1 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01]; ring
  rw [← sub_pos (b := 2 * polarElasticMatrix t0 t1 r0 0 φ0 φ1 θ 0 2 ^ 2), hb1, hb2, hb3]
  constructor
  · rintro ⟨htr, ht1⟩
    have ht0 : 0 < t0 := by linarith
    have hsq' : 0 < t0 ^ 2 - r0 ^ 2 := by
      have : t0 ^ 2 - r0 ^ 2 = (t0 - r0) * (t0 + r0) := by ring
      rw [this]; exact mul_pos htr (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have ht0 : 0 < t0 := by linarith
    have hsum : 0 < t0 + r0 := by linarith
    have hfac : 0 < (t0 - r0) * (t0 + r0) := by linarith
    exact ⟨(pos_iff_pos_of_mul_pos hfac).mpr hsum, by linarith⟩

/-- Square-symmetric technical-constant bounds (Eqs. (50)–(51)): when `E₁ = E₂` and `η₁₂,₂ =
-η₁₂,₁`, positive definiteness of `kelvinComplianceOfTechnical` is equivalent to Eq. (50):
`E₁ > 0, G₁₂ > 0, E₁ + 2G₁₂(1 + ν₁₂) > 0, E₁(1 + ν₁₂) - 2G₁₂ η₁₂,₁² > 0, 1 - ν₁₂ > 0`
(and in a symmetry frame where `η₁₂,₁ = 0`, this reduces to Eq. (51): `E₁ > 0, G₁₂ > 0,
-1 < ν₁₂ < 1`). -/
theorem posDef_squareSymmetricTechnical_iff (E1 G12 nu12 eta1 : ℝ) :
    (kelvinComplianceOfTechnical E1 E1 G12 nu12 eta1 (-eta1)).PosDef ↔
      0 < E1 ∧ 0 < G12 ∧
      0 < E1 + 2 * G12 * (1 + nu12) ∧
      0 < E1 * (1 + nu12) - 2 * G12 * eta1 ^ 2 ∧
      0 < 1 - nu12 := by
  rw [posDef_technical_iff_practical_bounds]
  have h4id : E1 * E1 + G12 * (E1 + E1 * (1 + 2 * nu12)) =
      E1 * (E1 + 2 * G12 * (1 + nu12)) := by ring
  have h5id : E1 * E1 * (E1 + E1 * (1 + 2 * nu12)) - G12 * (E1 * eta1 - E1 * (-eta1)) ^ 2 =
      2 * E1 ^ 2 * (E1 * (1 + nu12) - 2 * G12 * eta1 ^ 2) := by ring
  have h6id : E1 * (E1 - G12 * (-eta1) ^ 2) -
      E1 * (E1 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * (-eta1) * nu12)) =
      E1 * (1 - nu12) * (E1 * (1 + nu12) - 2 * G12 * eta1 ^ 2) := by ring
  rw [h4id, h5id, h6id]
  constructor
  · rintro ⟨he1, _, hg12, h4, h5, h6⟩
    have h4' : 0 < E1 + 2 * G12 * (1 + nu12) := (pos_iff_pos_of_mul_pos h4).mp he1
    have h5' : 0 < E1 * (1 + nu12) - 2 * G12 * eta1 ^ 2 :=
      (pos_iff_pos_of_mul_pos h5).mp (by positivity : 0 < 2 * E1 ^ 2)
    have hprod : 0 < (E1 * (1 - nu12)) * (E1 * (1 + nu12) - 2 * G12 * eta1 ^ 2) := by linarith
    have hE1mnu : 0 < E1 * (1 - nu12) := (pos_iff_pos_of_mul_pos hprod).mpr h5'
    exact ⟨he1, hg12, h4', h5', (pos_iff_pos_of_mul_pos hE1mnu).mp he1⟩
  · rintro ⟨he1, hg12, h4, h5, h1mnu⟩
    refine ⟨he1, he1, hg12, mul_pos he1 h4, ?_, ?_⟩
    · exact mul_pos (by positivity) h5
    · exact mul_pos (mul_pos he1 h1mnu) h5

theorem posDef_squareSymmetricFrameTechnical_iff (E1 G12 nu12 : ℝ) :
    (kelvinComplianceOfTechnical E1 E1 G12 nu12 0 0).PosDef ↔
      0 < E1 ∧ 0 < G12 ∧ 0 < E1 + 2 * G12 * (1 + nu12) ∧ -1 < nu12 ∧ nu12 < 1 := by
  have hsq := posDef_squareSymmetricTechnical_iff E1 G12 nu12 0
  rw [neg_zero] at hsq
  rw [hsq]
  constructor
  · rintro ⟨he1, hg12, h4, h5, h1mnu⟩
    have h5' : 0 < E1 * (1 + nu12) := by linarith
    have h1pnu : 0 < 1 + nu12 := (pos_iff_pos_of_mul_pos h5').mp he1
    exact ⟨he1, hg12, h4, by linarith, by linarith⟩
  · rintro ⟨he1, hg12, h4, hlo, hhi⟩
    have h1pnu : 0 < 1 + nu12 := by linarith
    have h1mnu : 0 < 1 - nu12 := by linarith
    refine ⟨he1, hg12, h4, ?_, h1mnu⟩
    nlinarith

end SquareSymmetryBounds

/-! ### `R₀`-Orthotropy (Eqs. (52)–(56)) -/

section R0OrthotropyBounds

private noncomputable def kelvinRot2D (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ ^ 2, Real.sin θ ^ 2, Real.sqrt 2 * Real.sin θ * Real.cos θ],
      ![Real.sin θ ^ 2, Real.cos θ ^ 2, -(Real.sqrt 2 * Real.sin θ * Real.cos θ)],
      ![-(Real.sqrt 2 * Real.sin θ * Real.cos θ), Real.sqrt 2 * Real.sin θ * Real.cos θ,
        Real.cos θ ^ 2 - Real.sin θ ^ 2]]

private lemma kelvinRot2D_00 (θ : ℝ) : kelvinRot2D θ 0 0 = Real.cos θ ^ 2 := by rfl
private lemma kelvinRot2D_01 (θ : ℝ) : kelvinRot2D θ 0 1 = Real.sin θ ^ 2 := by rfl
private lemma kelvinRot2D_02 (θ : ℝ) :
    kelvinRot2D θ 0 2 = Real.sqrt 2 * Real.sin θ * Real.cos θ := by rfl
private lemma kelvinRot2D_10 (θ : ℝ) : kelvinRot2D θ 1 0 = Real.sin θ ^ 2 := by rfl
private lemma kelvinRot2D_11 (θ : ℝ) : kelvinRot2D θ 1 1 = Real.cos θ ^ 2 := by rfl
private lemma kelvinRot2D_12 (θ : ℝ) :
    kelvinRot2D θ 1 2 = -(Real.sqrt 2 * Real.sin θ * Real.cos θ) := by rfl
private lemma kelvinRot2D_20 (θ : ℝ) :
    kelvinRot2D θ 2 0 = -(Real.sqrt 2 * Real.sin θ * Real.cos θ) := by rfl
private lemma kelvinRot2D_21 (θ : ℝ) :
    kelvinRot2D θ 2 1 = Real.sqrt 2 * Real.sin θ * Real.cos θ := by rfl
private lemma kelvinRot2D_22 (θ : ℝ) :
    kelvinRot2D θ 2 2 = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by rfl

private lemma kelvinRot2D_mul_transpose (θ : ℝ) : kelvinRot2D θ * (kelvinRot2D θ)ᵀ = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kelvinRot2D_00, kelvinRot2D_01, kelvinRot2D_02,
      kelvinRot2D_10, kelvinRot2D_11, kelvinRot2D_12, kelvinRot2D_20, kelvinRot2D_21,
      kelvinRot2D_22] <;>
    norm_num
  · calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            (Real.sqrt 2 * Real.sqrt 2 - 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [hsq, hsc]; ring
  · calc
      _ = (2 - Real.sqrt 2 * Real.sqrt 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 0 := by rw [hsq]; ring
  · ring
  · calc
      _ = (2 - Real.sqrt 2 * Real.sqrt 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 0 := by rw [hsq]; ring
  · calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            (Real.sqrt 2 * Real.sqrt 2 - 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [hsq, hsc]; ring
  · ring
  · ring
  · ring
  · calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            2 * (Real.sqrt 2 * Real.sqrt 2 - 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [hsq, hsc]; ring

private lemma kelvinRot2D_transpose_mul (θ : ℝ) : (kelvinRot2D θ)ᵀ * kelvinRot2D θ = 1 := by
  have hneg : (kelvinRot2D θ)ᵀ = kelvinRot2D (-θ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kelvinRot2D, Real.cos_neg, Real.sin_neg]
  have hpos : kelvinRot2D θ = (kelvinRot2D (-θ))ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kelvinRot2D, Real.cos_neg, Real.sin_neg]
  rw [hneg]
  calc
    kelvinRot2D (-θ) * kelvinRot2D θ = kelvinRot2D (-θ) * (kelvinRot2D (-θ))ᵀ := by rw [hpos]
    _ = 1 := kelvinRot2D_mul_transpose (-θ)

private lemma kelvinRot2D_conj_polar (T0 T1 R0 R1 θ : ℝ) :
    kelvinRot2D θ * polarElasticMatrix T0 T1 R0 R1 0 0 0 * (kelvinRot2D θ)ᵀ =
      polarElasticMatrix T0 T1 R0 R1 0 0 θ := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc2 : Real.cos (2 * (0 - θ)) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    have h1 : 2 * (0 - θ) = -(2 * θ) := by ring
    rw [h1, Real.cos_neg, Real.cos_two_mul]; linarith [hsc]
  have hs2 : Real.sin (2 * (0 - θ)) = -(2 * Real.sin θ * Real.cos θ) := by
    have h1 : 2 * (0 - θ) = -(2 * θ) := by ring
    rw [h1, Real.sin_neg, Real.sin_two_mul]
  have hc4 : Real.cos (4 * (0 - θ)) =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2 := by
    have h1 : 4 * (0 - θ) = 2 * (2 * (0 - θ)) := by ring
    have h2 : Real.cos (2 * (0 - θ)) ^ 2 + Real.sin (2 * (0 - θ)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    rw [h1, Real.cos_two_mul, ← h2, hc2, hs2]; ring
  have hs4 : Real.sin (4 * (0 - θ)) =
      -(4 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) := by
    have h1 : 4 * (0 - θ) = 2 * (2 * (0 - θ)) := by ring
    rw [h1, Real.sin_two_mul, hc2, hs2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, kelvinRot2D_00, kelvinRot2D_01, kelvinRot2D_02, kelvinRot2D_10,
      kelvinRot2D_11, kelvinRot2D_12, kelvinRot2D_20, kelvinRot2D_21, kelvinRot2D_22,
      polarElasticMatrix_apply_00, polarElasticMatrix_apply_01, polarElasticMatrix_apply_02,
      polarElasticMatrix_apply_10, polarElasticMatrix_apply_11, polarElasticMatrix_apply_12,
      polarElasticMatrix_apply_20, polarElasticMatrix_apply_21, polarElasticMatrix_apply_22,
      sub_zero, mul_zero, add_zero, Real.cos_zero, Real.sin_zero, mul_one] <;>
    (try rw [hc4]) <;> (try rw [hs4]) <;> (try rw [hc2]) <;> (try rw [hs2])
  · calc
      _ = T0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            2 * T1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2) +
            4 * R1 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            2 * (Real.sqrt 2 * Real.sqrt 2 - 2) * (T0 - R0) *
              Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = _ := by rw [hsq, hsc]; ring
  · calc
      _ = -T0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            2 * T1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 -
            R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2) +
            2 * (2 - Real.sqrt 2 * Real.sqrt 2) * (T0 - R0) *
              Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = _ := by rw [hsq, hsc]; ring
  · calc
      _ = Real.sqrt 2 *
            (-(4 * R0 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) -
              4 * R1 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = _ := by rw [hsc]; ring
  · calc
      _ = -T0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            2 * T1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 -
            R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2) +
            2 * (2 - Real.sqrt 2 * Real.sqrt 2) * (T0 - R0) *
              Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = _ := by rw [hsq, hsc]; ring
  · calc
      _ = T0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            2 * T1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
            R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2) -
            4 * R1 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            2 * (Real.sqrt 2 * Real.sqrt 2 - 2) * (T0 - R0) *
              Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = _ := by rw [hsq, hsc]; ring
  · calc
      _ = Real.sqrt 2 *
            (4 * R0 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              4 * R1 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = _ := by rw [hsc]; ring
  · calc
      _ = Real.sqrt 2 *
            (-(4 * R0 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) -
              4 * R1 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = _ := by rw [hsc]; ring
  · calc
      _ = Real.sqrt 2 *
            (4 * R0 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              4 * R1 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = _ := by rw [hsc]; ring
  · have hid : (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 +
        4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
    calc
      _ = 2 * (T0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 +
                2 * (Real.sqrt 2 * Real.sqrt 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2) -
              R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - (2 * Real.sin θ * Real.cos θ) ^ 2) +
              2 * (Real.sqrt 2 * Real.sqrt 2 - 2) * R0 *
                Real.sin θ ^ 2 * Real.cos θ ^ 2) := by ring
      _ = 2 * (T0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 +
                4 * Real.sin θ ^ 2 * Real.cos θ ^ 2) -
              R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 -
                (2 * Real.sin θ * Real.cos θ) ^ 2)) := by rw [hsq]; ring
      _ = 2 * (T0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 -
              R0 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 -
                (2 * Real.sin θ * Real.cos θ) ^ 2)) := by rw [hid]
      _ = _ := by rw [hsc]; ring

private lemma r0Orthotropy_mul_zero_angle {T0 T1 R1 : ℝ}
    (hT0 : T0 ≠ 0) (hdet : T0 * T1 - 2 * R1 ^ 2 ≠ 0) :
    let Δ := T0 * T1 - 2 * R1 ^ 2
    polarElasticMatrix T0 T1 0 R1 0 0 0 *
      polarElasticMatrix ((T0 * T1 - R1 ^ 2) / (4 * T0 * Δ)) (T0 / (16 * Δ))
        (R1 ^ 2 / (4 * T0 * Δ)) (R1 / (8 * Δ)) (Real.pi / 2) (Real.pi / 2) 0 = 1 := by
  dsimp only
  have hcos4 : Real.cos (4 * (Real.pi / 2 - 0)) = 1 := by
    have : 4 * (Real.pi / 2 - 0) = 2 * Real.pi := by ring
    rw [this, Real.cos_two_pi]
  have hsin4 : Real.sin (4 * (Real.pi / 2 - 0)) = 0 := by
    have : 4 * (Real.pi / 2 - 0) = 2 * Real.pi := by ring
    rw [this, Real.sin_two_pi]
  have hcos2 : Real.cos (2 * (Real.pi / 2 - 0)) = -1 := by
    have : 2 * (Real.pi / 2 - 0) = Real.pi := by ring
    rw [this, Real.cos_pi]
  have hsin2 : Real.sin (2 * (Real.pi / 2 - 0)) = 0 := by
    have : 2 * (Real.pi / 2 - 0) = Real.pi := by ring
    rw [this, Real.sin_pi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_02, polarElasticMatrix_apply_10, polarElasticMatrix_apply_11,
      polarElasticMatrix_apply_12, polarElasticMatrix_apply_20, polarElasticMatrix_apply_21,
      polarElasticMatrix_apply_22, hcos4, hsin4, hcos2, hsin2] <;>
    norm_num <;>
    (field_simp [hT0, hdet]; ring)

/-- Inversion of a positive-definite `R₀`-orthotropic stiffness matrix `[C]` (`R₀ = 0`, i.e.,
`T₀ > 0`, `R₁ ≥ 0`, `T₀ T₁ - 2 R₁² > 0`): its compliance matrix `[S] = [C]⁻¹` satisfies
`polarR0 S = polarR1 S ^ 2 / polarT1 S` and `polarC1 S = 8 * polarR1 S ^ 2 * polarR0 S` (`k = 0`)
(Eq. (52)), with `φ₀ = Φ₁ + π/2`, `φ₁ = Φ₁ + π/2` (so `φ₀ - φ₁ = 0`). -/
theorem r0Orthotropy_stiffness_inverse_polar {T0 T1 R1 Φ1 θ : ℝ}
    (hT0 : 0 < T0) (hR1 : 0 ≤ R1) (hdet : 0 < T0 * T1 - 2 * R1 ^ 2) :
    let C := polarElasticMatrix T0 T1 0 R1 0 Φ1 θ
    let Δ := T0 * T1 - 2 * R1 ^ 2
    let S := polarElasticMatrix ((T0 * T1 - R1 ^ 2) / (4 * T0 * Δ)) (T0 / (16 * Δ))
      (R1 ^ 2 / (4 * T0 * Δ)) (R1 / (8 * Δ)) (Φ1 + Real.pi / 2) (Φ1 + Real.pi / 2) θ
    C * S = 1 ∧
      polarR0 S = polarR1 S ^ 2 / polarT1 S ∧
      polarC1 S = 8 * polarR1 S ^ 2 * polarR0 S := by
  dsimp only
  set Δ := T0 * T1 - 2 * R1 ^ 2
  set t0s := (T0 * T1 - R1 ^ 2) / (4 * T0 * Δ)
  set t1s := T0 / (16 * Δ)
  set r0s := R1 ^ 2 / (4 * T0 * Δ)
  set r1s := R1 / (8 * Δ)
  have ht1_pos : 0 < t1s := by dsimp only [t1s]; positivity
  have hr0s : 0 ≤ r0s := by dsimp only [r0s]; positivity
  have hr1s : 0 ≤ r1s := by dsimp only [r1s]; positivity
  have hC_shift :
      polarElasticMatrix T0 T1 0 R1 0 Φ1 θ = polarElasticMatrix T0 T1 0 R1 0 0 (θ - Φ1) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [polarElasticMatrix_apply_00]
    · simp [polarElasticMatrix_apply_01]
    · simp [polarElasticMatrix_apply_02]
    · simp [polarElasticMatrix_apply_10]
    · simp [polarElasticMatrix_apply_11]
    · simp [polarElasticMatrix_apply_12]
    · simp [polarElasticMatrix_apply_20]
    · simp [polarElasticMatrix_apply_21]
    · simp [polarElasticMatrix_apply_22]
  have hS_shift :
      polarElasticMatrix t0s t1s r0s r1s (Φ1 + Real.pi / 2) (Φ1 + Real.pi / 2) θ =
        polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) (θ - Φ1) := by
    have ha4 : 4 * (Φ1 + Real.pi / 2 - θ) = 4 * (Real.pi / 2 - (θ - Φ1)) := by ring
    have ha2 : 2 * (Φ1 + Real.pi / 2 - θ) = 2 * (Real.pi / 2 - (θ - Φ1)) := by ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp [polarElasticMatrix_apply_00, ha4, ha2]
    · simp [polarElasticMatrix_apply_01, ha4]
    · simp [polarElasticMatrix_apply_02, ha4, ha2]
    · simp [polarElasticMatrix_apply_10, ha4]
    · simp [polarElasticMatrix_apply_11, ha4, ha2]
    · simp [polarElasticMatrix_apply_12, ha4, ha2]
    · simp [polarElasticMatrix_apply_20, ha4, ha2]
    · simp [polarElasticMatrix_apply_21, ha4, ha2]
    · simp [polarElasticMatrix_apply_22, ha4]
  have hS_rot :
      kelvinRot2D (θ - Φ1) *
          polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) 0 *
          (kelvinRot2D (θ - Φ1))ᵀ =
        polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) (θ - Φ1) := by
    have hneg_l :
        polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) 0 =
          polarElasticMatrix t0s t1s r0s (-r1s) 0 0 0 := by
      have hc4 : Real.cos (4 * (Real.pi / 2 - 0)) = 1 := by
        have : 4 * (Real.pi / 2 - 0) = 2 * Real.pi := by ring
        rw [this, Real.cos_two_pi]
      have hs4 : Real.sin (4 * (Real.pi / 2 - 0)) = 0 := by
        have : 4 * (Real.pi / 2 - 0) = 2 * Real.pi := by ring
        rw [this, Real.sin_two_pi]
      have hc2 : Real.cos (2 * (Real.pi / 2 - 0)) = -1 := by
        have : 2 * (Real.pi / 2 - 0) = Real.pi := by ring
        rw [this, Real.cos_pi]
      have hs2 : Real.sin (2 * (Real.pi / 2 - 0)) = 0 := by
        have : 2 * (Real.pi / 2 - 0) = Real.pi := by ring
        rw [this, Real.sin_pi]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [polarElasticMatrix_apply_00, polarElasticMatrix_apply_00, hc4, hc2]
        simp [Real.cos_zero]
      · rw [polarElasticMatrix_apply_01, polarElasticMatrix_apply_01, hc4]
        simp [Real.cos_zero]
      · rw [polarElasticMatrix_apply_02, polarElasticMatrix_apply_02, hs4, hs2]
        simp [Real.sin_zero]
      · rw [polarElasticMatrix_apply_10, polarElasticMatrix_apply_10, hc4]
        simp [Real.cos_zero]
      · rw [polarElasticMatrix_apply_11, polarElasticMatrix_apply_11, hc4, hc2]
        simp [Real.cos_zero]
      · rw [polarElasticMatrix_apply_12, polarElasticMatrix_apply_12, hs4, hs2]
        simp [Real.sin_zero]
      · rw [polarElasticMatrix_apply_20, polarElasticMatrix_apply_20, hs4, hs2]
        simp [Real.sin_zero]
      · rw [polarElasticMatrix_apply_21, polarElasticMatrix_apply_21, hs4, hs2]
        simp [Real.sin_zero]
      · rw [polarElasticMatrix_apply_22, polarElasticMatrix_apply_22, hc4]
        simp [Real.cos_zero]
    have hneg_r :
        polarElasticMatrix t0s t1s r0s (-r1s) 0 0 (θ - Φ1) =
          polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) (θ - Φ1) := by
      have hc4 : Real.cos (4 * (Real.pi / 2 - (θ - Φ1))) = Real.cos (4 * (0 - (θ - Φ1))) := by
        have : 4 * (Real.pi / 2 - (θ - Φ1)) = 4 * (0 - (θ - Φ1)) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi]
      have hs4 : Real.sin (4 * (Real.pi / 2 - (θ - Φ1))) = Real.sin (4 * (0 - (θ - Φ1))) := by
        have : 4 * (Real.pi / 2 - (θ - Φ1)) = 4 * (0 - (θ - Φ1)) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi]
      have hc2 : Real.cos (2 * (Real.pi / 2 - (θ - Φ1))) = -Real.cos (2 * (0 - (θ - Φ1))) := by
        have : 2 * (Real.pi / 2 - (θ - Φ1)) = 2 * (0 - (θ - Φ1)) + Real.pi := by ring
        rw [this, Real.cos_add_pi]
      have hs2 : Real.sin (2 * (Real.pi / 2 - (θ - Φ1))) = -Real.sin (2 * (0 - (θ - Φ1))) := by
        have : 2 * (Real.pi / 2 - (θ - Φ1)) = 2 * (0 - (θ - Φ1)) + Real.pi := by ring
        rw [this, Real.sin_add_pi]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [polarElasticMatrix_apply_00, polarElasticMatrix_apply_00, hc4, hc2]; ring
      · rw [polarElasticMatrix_apply_01, polarElasticMatrix_apply_01, hc4]
      · rw [polarElasticMatrix_apply_02, polarElasticMatrix_apply_02, hs4, hs2]; ring
      · rw [polarElasticMatrix_apply_10, polarElasticMatrix_apply_10, hc4]
      · rw [polarElasticMatrix_apply_11, polarElasticMatrix_apply_11, hc4, hc2]; ring
      · rw [polarElasticMatrix_apply_12, polarElasticMatrix_apply_12, hs4, hs2]; ring
      · rw [polarElasticMatrix_apply_20, polarElasticMatrix_apply_20, hs4, hs2]; ring
      · rw [polarElasticMatrix_apply_21, polarElasticMatrix_apply_21, hs4, hs2]; ring
      · rw [polarElasticMatrix_apply_22, polarElasticMatrix_apply_22, hc4]
    rw [hneg_l, ← hneg_r]
    exact kelvinRot2D_conj_polar t0s t1s r0s (-r1s) (θ - Φ1)
  have hCS : polarElasticMatrix T0 T1 0 R1 0 Φ1 θ *
      polarElasticMatrix t0s t1s r0s r1s (Φ1 + Real.pi / 2) (Φ1 + Real.pi / 2) θ = 1 := by
    rw [hC_shift, hS_shift, ← kelvinRot2D_conj_polar T0 T1 0 R1 (θ - Φ1), ← hS_rot]
    calc
      kelvinRot2D (θ - Φ1) * polarElasticMatrix T0 T1 0 R1 0 0 0 * (kelvinRot2D (θ - Φ1))ᵀ *
          (kelvinRot2D (θ - Φ1) *
            polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) 0 *
            (kelvinRot2D (θ - Φ1))ᵀ)
        = kelvinRot2D (θ - Φ1) * polarElasticMatrix T0 T1 0 R1 0 0 0 *
            ((kelvinRot2D (θ - Φ1))ᵀ * kelvinRot2D (θ - Φ1)) *
            polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) 0 *
            (kelvinRot2D (θ - Φ1))ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = kelvinRot2D (θ - Φ1) * (polarElasticMatrix T0 T1 0 R1 0 0 0 *
            polarElasticMatrix t0s t1s r0s r1s (Real.pi / 2) (Real.pi / 2) 0) *
            (kelvinRot2D (θ - Φ1))ᵀ := by
          rw [kelvinRot2D_transpose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [r0Orthotropy_mul_zero_angle hT0.ne' hdet.ne', Matrix.mul_one,
            kelvinRot2D_mul_transpose]
  have hconv := polar_converse_formulas (T0 := t0s) (T1 := t1s) (R0 := r0s) (R1 := r1s)
    (Φ0 := Φ1 + Real.pi / 2) (Φ1 := Φ1 + Real.pi / 2) (θ := θ) hr0s hr1s
  have hc1 := polarC1_eq_polar t0s t1s r0s r1s (Φ1 + Real.pi / 2) (Φ1 + Real.pi / 2) θ
  have hr_eq : r0s = r1s ^ 2 / t1s := by
    dsimp only [r0s, r1s, t1s]
    field_simp [hT0.ne', hdet.ne']; ring
  refine ⟨hCS, ?_, ?_⟩
  · rw [hconv.2.2.1, hconv.2.2.2, hconv.2.1, hr_eq]
  · rw [hc1, hconv.2.2.1, hconv.2.2.2]; simp

/-- Polar bounds for `R₀`-orthotropy (Eqs. (53)–(54)): when `r₀ = r₁² / t₁` and `φ₀ = φ₁`, positive
definiteness reduces to `t₀ - r₁² / t₁ > 0 ∧ t₁(t₀ + r₁² / t₁) - 2 r₁² > 0` (and equivalently
`t₁ > 0 ∧ t₀ t₁ - r₁² > 0`). -/
theorem posDef_r0OrthotropicPolar_iff {t0 t1 r1 φ1 θ : ℝ} (ht1_ne : t1 ≠ 0) :
    (0 ≤ r1 ^ 2 / t1 ∧
      ((polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ).PosDef ↔
        0 < t0 - r1 ^ 2 / t1 ∧ 0 < t1 * (t0 + r1 ^ 2 / t1) - 2 * r1 ^ 2)) ∨
    t1 ≤ 0 := by
  by_cases ht1 : 0 < t1
  · left
    have hr0 : 0 ≤ r1 ^ 2 / t1 := by positivity
    refine ⟨hr0, ?_⟩
    rw [posDef_polarElasticMatrix_iff hr0]
    have hcos : Real.cos (4 * (φ1 - φ1)) = 1 := by simp
    have hid :
        t1 * (t0 ^ 2 - (r1 ^ 2 / t1) ^ 2) - 2 * r1 ^ 2 * (t0 - r1 ^ 2 / t1 * 1) =
          (t0 - r1 ^ 2 / t1) * (t1 * (t0 + r1 ^ 2 / t1) - 2 * r1 ^ 2) := by
      field_simp [ht1.ne']; ring
    rw [hcos, hid]
    constructor
    · rintro ⟨h1, hprod⟩
      exact ⟨h1, (pos_iff_pos_of_mul_pos hprod).mp h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, mul_pos h1 h2⟩
  · right; exact le_of_not_gt ht1

/-- Sharp two-condition polar and Cartesian equivalence for `R₀`-orthotropy (`r₀ = r₁² / t₁`,
`φ₀ = φ₁`, Eqs. (53)–(55)): `S.PosDef ↔ S₁₁ + 2S₁₂ + S₂₂ > 0 ∧
2(S₁₁S₂₂ - S₁₂²) + S₆₆(S₁₁ + 2S₁₂ + S₂₂) - (S₁₆ + S₂₆)² > 0`. -/
theorem posDef_r0OrthotropicCartesian_iff {t0 t1 r1 φ1 θ : ℝ} (ht1 : 0 < t1) :
    let S := polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ
    (S.PosDef ↔ 0 < t0 - r1 ^ 2 / t1 ∧ 0 < t1 * (t0 + r1 ^ 2 / t1) - 2 * r1 ^ 2) ∧
    (S.PosDef ↔
      0 < S 0 0 + 2 * S 0 1 + S 1 1 ∧
      0 < 2 * (S 0 0 * S 1 1 - S 0 1 ^ 2) + S 2 2 * (S 0 0 + 2 * S 0 1 + S 1 1) -
        (S 0 2 + S 1 2) ^ 2) := by
  dsimp only
  have hpol_iff :
      (polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ).PosDef ↔
        0 < t0 - r1 ^ 2 / t1 ∧ 0 < t1 * (t0 + r1 ^ 2 / t1) - 2 * r1 ^ 2 := by
    rcases posDef_r0OrthotropicPolar_iff (t0 := t0) (t1 := t1) (r1 := r1) (φ1 := φ1) (θ := θ)
        ht1.ne' with ⟨_, h⟩ | hle
    · exact h
    · linarith
  have hb1 :
      polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 0 +
          2 * polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 1 +
          polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 1 1 = 8 * t1 := by
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_11]; ring
  have hb2 :
      2 * (polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 0 *
            polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 1 1 -
          polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 1 ^ 2) +
        polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 2 2 *
          (polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 0 +
            2 * polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 1 +
            polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 1 1) -
        (polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 0 2 +
          polarElasticMatrix t0 t1 (r1 ^ 2 / t1) r1 φ1 φ1 θ 1 2) ^ 2 =
      32 * (t0 * t1 - r1 ^ 2) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htrig2 : Real.cos (2 * (φ1 - θ)) ^ 2 + Real.sin (2 * (φ1 - θ)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_11,
      polarElasticMatrix_apply_01, polarElasticMatrix_apply_22,
      polarElasticMatrix_apply_02, polarElasticMatrix_apply_12]
    set c2 := Real.cos (2 * (φ1 - θ))
    set s2 := Real.sin (2 * (φ1 - θ))
    set c4 := Real.cos (4 * (φ1 - θ))
    set r0 := r1 ^ 2 / t1
    calc
      2 * ((t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2) * (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2) -
          (-t0 + 2 * t1 - r0 * c4) ^ 2) +
        2 * (t0 - r0 * c4) * (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2 +
          2 * (-t0 + 2 * t1 - r0 * c4) + (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2)) -
        (Real.sqrt 2 * (r0 * Real.sin (4 * (φ1 - θ)) + 2 * r1 * s2) +
          Real.sqrt 2 * (-r0 * Real.sin (4 * (φ1 - θ)) + 2 * r1 * s2)) ^ 2
        = 32 * t0 * t1 - 16 * r1 ^ 2 * (2 * c2 ^ 2) - 16 * Real.sqrt 2 ^ 2 * r1 ^ 2 * s2 ^ 2 := by
          ring
      _ = 32 * t0 * t1 - 32 * r1 ^ 2 * (c2 ^ 2 + s2 ^ 2) := by rw [hsq]; ring
      _ = 32 * (t0 * t1 - r1 ^ 2) := by rw [htrig2]; ring
  refine ⟨hpol_iff, ?_⟩
  rw [hpol_iff, hb2, hb1]
  have hid1 : t0 - r1 ^ 2 / t1 = (t0 * t1 - r1 ^ 2) / t1 := by field_simp [ht1.ne']
  have hid2 : t1 * (t0 + r1 ^ 2 / t1) - 2 * r1 ^ 2 = t0 * t1 - r1 ^ 2 := by
    field_simp [ht1.ne']; ring
  rw [hid1, hid2]
  constructor
  · rintro ⟨_, hprod⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨_, h32⟩
    have hpos : 0 < t0 * t1 - r1 ^ 2 := by linarith
    exact ⟨div_pos hpos ht1, hpos⟩

/-- Technical-constant bounds for `R₀`-orthotropy (Eq. (56)): when `E₁, E₂, G₁₂ > 0`, the two
Cartesian conditions of Eq. (55) are equivalent to `E₁ + E₂(1 - 2 ν₁₂) > 0` and
`E₁²(E₂ - G₁₂ η₁₂,₂²) - E₂² G₁₂(η₁₂,₁² + 4 ν₁₂²) +
E₁ E₂ [E₂(1 - 2 ν₁₂) + 2 G₁₂(2 - η₁₂,₁ η₁₂,₂)] > 0`. -/
theorem r0OrthotropicTechnical_bounds_iff {E1 E2 G12 nu12 eta1 eta2 : ℝ}
    (hE1 : 0 < E1) (hE2 : 0 < E2) (hG12 : 0 < G12) :
    let S := kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2
    (0 < S 0 0 + 2 * S 0 1 + S 1 1 ∧
      0 < 2 * (S 0 0 * S 1 1 - S 0 1 ^ 2) + S 2 2 * (S 0 0 + 2 * S 0 1 + S 1 1) -
        (S 0 2 + S 1 2) ^ 2) ↔
      0 < E1 + E2 * (1 - 2 * nu12) ∧
      0 < E1 ^ 2 * (E2 - G12 * eta2 ^ 2) - E2 ^ 2 * G12 * (eta1 ^ 2 + 4 * nu12 ^ 2) +
        E1 * E2 * (E2 * (1 - 2 * nu12) + 2 * G12 * (2 - eta1 * eta2)) := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hid1 :
      kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 +
          2 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1 +
          kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1 =
        (E1 + E2 * (1 - 2 * nu12)) / (E1 * E2) := by
    simp only [kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_01,
      kelvinComplianceOfTechnical_apply_11]
    field_simp [hE1.ne', hE2.ne']; ring
  have hid2 :
      2 * (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 *
            kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1 -
          kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1 ^ 2) +
        kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 2 *
          (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 +
            2 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1 +
            kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1) -
        (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 2 +
          kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 2) ^ 2 =
      (E1 ^ 2 * (E2 - G12 * eta2 ^ 2) - E2 ^ 2 * G12 * (eta1 ^ 2 + 4 * nu12 ^ 2) +
          E1 * E2 * (E2 * (1 - 2 * nu12) + 2 * G12 * (2 - eta1 * eta2))) /
        (2 * E1 ^ 2 * E2 ^ 2 * G12) := by
    simp only [kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_11,
      kelvinComplianceOfTechnical_apply_01, kelvinComplianceOfTechnical_apply_22,
      kelvinComplianceOfTechnical_apply_02, kelvinComplianceOfTechnical_apply_12]
    field_simp [hE1.ne', hE2.ne', hG12.ne', hsq_ne]
    rw [hsq]; ring
  rw [hid2, hid1]
  have hden1 : 0 < E1 * E2 := by positivity
  have hden2 : 0 < 2 * E1 ^ 2 * E2 ^ 2 * G12 := by positivity
  rw [div_pos_iff_of_pos_right hden1, div_pos_iff_of_pos_right hden2]

end R0OrthotropyBounds

/-! ### `r₀`-Orthotropy (Eqs. (57)–(64)) -/

section LittleR0OrthotropyBounds

/-- Polar bounds for `r₀`-orthotropy (`r₀ = 0`, Eq. (57)): positive
definiteness of `polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ` is equivalent to
`t₀ > 0 ∧ t₀ t₁ - 2 r₁² > 0`. -/
theorem posDef_r0CompliancePolar_iff (t0 t1 r1 φ0 φ1 θ : ℝ) :
    (polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ).PosDef ↔ 0 < t0 ∧ 0 < t0 * t1 - 2 * r1 ^ 2 := by
  rw [posDef_polarElasticMatrix_iff le_rfl]
  have hid : t1 * (t0 ^ 2 - 0 ^ 2) - 2 * r1 ^ 2 * (t0 - 0 * Real.cos (4 * (φ0 - φ1))) =
      t0 * (t0 * t1 - 2 * r1 ^ 2) := by ring
  rw [hid, sub_zero]
  constructor
  · rintro ⟨ht0, hprod⟩
    exact ⟨ht0, (pos_iff_pos_of_mul_pos hprod).mp ht0⟩
  · rintro ⟨ht0, h2⟩
    exact ⟨ht0, mul_pos ht0 h2⟩

/-- Cartesian compliance form and bounds for `r₀`-orthotropy (Eqs. (58)–(60)): for `S =
polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ`, `S₁₂ = -t₀ + 2t₁`, `S₁₆ = S₂₆`, `S₆₆ = 2t₀`, and
`S.PosDef ↔ S₆₆ > 0 ∧ 4 S₆₆ (S₆₆ + 2 S₁₂) - (S₁₁ - S₂₂)² - 8 S₁₆² > 0`. -/
theorem posDef_r0ComplianceCartesian_iff (t0 t1 r1 φ0 φ1 θ : ℝ) :
    let S := polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ
    S 0 1 = -t0 + 2 * t1 ∧ S 0 2 = S 1 2 ∧ S 2 2 = 2 * t0 ∧
    (S.PosDef ↔
      0 < S 2 2 ∧
      0 < 4 * S 2 2 * (S 2 2 + 2 * S 0 1) - (S 0 0 - S 1 1) ^ 2 - 8 * S 0 2 ^ 2) := by
  dsimp only
  have h12 : polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 0 1 = -t0 + 2 * t1 := by
    simp only [polarElasticMatrix_apply_01]; ring
  have h16 : polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 0 2 =
      polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 1 2 := by
    simp only [polarElasticMatrix_apply_02, polarElasticMatrix_apply_12]; ring
  have h66 : polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 2 2 = 2 * t0 := by
    simp only [polarElasticMatrix_apply_22]; ring
  refine ⟨h12, h16, h66, ?_⟩
  rw [posDef_r0CompliancePolar_iff, h66]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig : Real.cos (2 * (φ1 - θ)) ^ 2 + Real.sin (2 * (φ1 - θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hb2 :
      4 * (2 * t0) * (2 * t0 + 2 * polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 0 1) -
        (polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 0 0 -
          polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 1 1) ^ 2 -
        8 * polarElasticMatrix t0 t1 0 r1 φ0 φ1 θ 0 2 ^ 2 =
      32 * (t0 * t1 - 2 * r1 ^ 2) := by
    simp only [polarElasticMatrix_apply_01, polarElasticMatrix_apply_00,
      polarElasticMatrix_apply_11, polarElasticMatrix_apply_02]
    set c2 := Real.cos (2 * (φ1 - θ))
    set s2 := Real.sin (2 * (φ1 - θ))
    calc
      4 * (2 * t0) * (2 * t0 + 2 * (-t0 + 2 * t1 - 0 * Real.cos (4 * (φ0 - θ)))) -
          (t0 + 2 * t1 + 0 * Real.cos (4 * (φ0 - θ)) + 4 * r1 * c2 -
            (t0 + 2 * t1 + 0 * Real.cos (4 * (φ0 - θ)) - 4 * r1 * c2)) ^ 2 -
          8 * (Real.sqrt 2 * (0 * Real.sin (4 * (φ0 - θ)) + 2 * r1 * s2)) ^ 2
        = 32 * t0 * t1 - 64 * r1 ^ 2 * c2 ^ 2 - 32 * Real.sqrt 2 ^ 2 * r1 ^ 2 * s2 ^ 2 := by
          ring
      _ = 32 * t0 * t1 - 64 * r1 ^ 2 * (c2 ^ 2 + s2 ^ 2) := by rw [hsq]; ring
      _ = 32 * (t0 * t1 - 2 * r1 ^ 2) := by rw [htrig]; ring
  rw [hb2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- General-frame technical-constant bounds for `r₀`-orthotropy (Eq. (62)): when `E₁, E₂, G₁₂ > 0`,
`4 S₆₆(S₆₆ + 2 S₁₂) - (S₁₁ - S₂₂)² - 8 S₁₆² > 0` is equivalent to
`E₁ E₂²(E₁ - 4 ν₁₂ G₁₂) - (E₂ - E₁)² G₁₂² - 4 η₁₂,₁² E₂² G₁₂² > 0`. -/
theorem r0ComplianceTechnical_bound_iff {E1 E2 G12 nu12 eta1 eta2 : ℝ}
    (hE1 : 0 < E1) (hE2 : 0 < E2) (hG12 : 0 < G12) :
    let S := kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2
    0 < 4 * S 2 2 * (S 2 2 + 2 * S 0 1) - (S 0 0 - S 1 1) ^ 2 - 8 * S 0 2 ^ 2 ↔
      0 < E1 * E2 ^ 2 * (E1 - 4 * nu12 * G12) - (E2 - E1) ^ 2 * G12 ^ 2 -
        4 * eta1 ^ 2 * E2 ^ 2 * G12 ^ 2 := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hid :
      4 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 2 *
          (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 2 +
            2 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1) -
        (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 -
          kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1) ^ 2 -
        8 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 2 ^ 2 =
      (E1 * E2 ^ 2 * (E1 - 4 * nu12 * G12) - (E2 - E1) ^ 2 * G12 ^ 2 -
          4 * eta1 ^ 2 * E2 ^ 2 * G12 ^ 2) /
        (E1 ^ 2 * E2 ^ 2 * G12 ^ 2) := by
    simp only [kelvinComplianceOfTechnical_apply_22, kelvinComplianceOfTechnical_apply_01,
      kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_11,
      kelvinComplianceOfTechnical_apply_02]
    field_simp [hE1.ne', hE2.ne', hG12.ne', hsq_ne]
    rw [hsq]; ring
  rw [hid]
  exact div_pos_iff_of_pos_right (by positivity : 0 < E1 ^ 2 * E2 ^ 2 * G12 ^ 2)

/-- Principal-axis `r₀`-orthotropic bounds (Eqs. (63)–(64)): when `r₀ = 0` and `φ₁ - θ = 0`
(orthotropy axes), `t₀ = 1/(4G₁₂)`, `t₁ = (1/(4G₁₂) - ν₁₂/E₁)/2`, `r₁ = ((1 + ν₁₂)/E₁ -
1/(2G₁₂))/4`, and if additionally `E₂ > 0`, positive definiteness reduces to
`E₂ > 0 ∧ G₁₂ > 0 ∧ E₁ > G₁₂(1 + ν₁₂)²`. -/
theorem posDef_r0CompliancePrincipal_iff {t0 t1 r1 E1 E2 G12 nu12 : ℝ}
    (hS11 : 1 / E1 = t0 + 2 * t1 + 4 * r1)
    (hS12 : -nu12 / E1 = -t0 + 2 * t1)
    (hS66 : 1 / (2 * G12) = 2 * t0)
    (hE1 : E1 ≠ 0) (hG12 : G12 ≠ 0) :
    t0 = 1 / (4 * G12) ∧
    t1 = (1 / (4 * G12) - nu12 / E1) / 2 ∧
    r1 = ((1 + nu12) / E1 - 1 / (2 * G12)) / 4 ∧
    ((polarElasticMatrix t0 t1 0 r1 0 0 0).PosDef ∧ 0 < E2 ↔
      0 < E2 ∧ 0 < G12 ∧ G12 * (1 + nu12) ^ 2 < E1) := by
  have ht0 : t0 = 1 / (4 * G12) := by
    have : t0 = (1 / (2 * G12)) / 2 := by linarith
    rw [this]; field_simp [hG12]; ring
  have ht1 : t1 = (1 / (4 * G12) - nu12 / E1) / 2 := by
    have : 2 * t1 = t0 + (-nu12 / E1) := by linarith
    rw [ht0] at this
    have hdiv : (1 / (4 * G12) + -nu12 / E1) / 2 = (1 / (4 * G12) - nu12 / E1) / 2 := by ring
    linarith [hdiv]
  have hr1 : r1 = ((1 + nu12) / E1 - 1 / (2 * G12)) / 4 := by
    have h4 : 4 * r1 = 1 / E1 - t0 - 2 * t1 := by linarith
    rw [ht0, ht1] at h4
    have hsub : 1 / E1 - 1 / (4 * G12) - 2 * ((1 / (4 * G12) - nu12 / E1) / 2) =
        (1 + nu12) / E1 - 1 / (2 * G12) := by field_simp [hE1, hG12]; ring
    linarith [h4, hsub]
  have hid : t0 * t1 - 2 * r1 ^ 2 = (E1 - G12 * (1 + nu12) ^ 2) / (8 * E1 ^ 2 * G12) := by
    rw [ht0, ht1, hr1]
    field_simp [hE1, hG12]; ring
  refine ⟨ht0, ht1, hr1, ?_⟩
  rw [posDef_r0CompliancePolar_iff]
  have hid' : 1 / (4 * G12) * ((1 / (4 * G12) - nu12 / E1) / 2) -
      2 * (((1 + nu12) / E1 - 1 / (2 * G12)) / 4) ^ 2 =
      (E1 - G12 * (1 + nu12) ^ 2) / (8 * E1 ^ 2 * G12) := by
    field_simp [hE1, hG12]; ring
  rw [ht0, ht1, hr1, hid']
  constructor
  · rintro ⟨⟨hg_q, hdet⟩, hE2⟩
    have hG : 0 < G12 := by
      have : 0 < 4 * G12 := one_div_pos.mp hg_q
      linarith
    have hden : 0 < 8 * E1 ^ 2 * G12 := by
      have : 0 < E1 ^ 2 := sq_pos_of_ne_zero hE1
      positivity
    have hnum : 0 < E1 - G12 * (1 + nu12) ^ 2 := (div_pos_iff_of_pos_right hden).mp hdet
    exact ⟨hE2, hG, by linarith⟩
  · rintro ⟨hE2, hG, hE_gt⟩
    have hE1_pos : 0 < E1 := by
      have : 0 ≤ G12 * (1 + nu12) ^ 2 := by positivity
      linarith
    have hden : 0 < 8 * E1 ^ 2 * G12 := by positivity
    refine ⟨⟨by positivity, ?_⟩, hE2⟩
    rw [div_pos_iff_of_pos_right hden]
    linarith

end LittleR0OrthotropyBounds

/-! ### Non-Vacuity Witnesses and Section 1 & 2 Errata Counterexamples -/

section WitnessesAndErrataCounterexamples

/-- Non-vacuity witness for isotropic planar compliance (`E = 10, ν = 1/5, G = 25/6`). -/
theorem witness_isotropic_posDef :
    IsIsotropicPolar 0 0 ∧ (polarElasticMatrix (3 / 50) (1 / 50) 0 0 0 0 0).PosDef ∧
      (kelvinComplianceOfTechnical 10 10 (25 / 6) (1 / 5) 0 0).PosDef := by
  rw [isIsotropicPolar_def]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [posDef_isotropicPolar_iff]; norm_num
  · rw [posDef_isotropicTechnical_iff (by norm_num) (by norm_num)]
    norm_num

/-- Non-vacuity witness for ordinary orthotropic compliance in principal axes
(`E₁ = 10, E₂ = 4, G₁₂ = 2, ν₁₂ = 1/4, η₁₂,₁ = η₁₂,₂ = 0`, with `k = 0`). -/
theorem witness_ordinaryOrthotropic_posDef :
    IsOrdinaryOrthotropicPolar 0 0 ∧
      (kelvinComplianceOfTechnical 10 4 2 (1 / 4) 0 0).PosDef := by
  rw [isOrdinaryOrthotropicPolar_def]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rw [posDef_orthotropicPrincipalTechnical_iff]
  norm_num

/-- Non-vacuity witness for square-symmetric compliance (`r₁ = 0`, `t₀ = 2, t₁ = 1, r₀ = 1` and
technical witness `E₁ = 10, G₁₂ = 2, ν₁₂ = 1/5, η₁₂,₁ = 1/2`). -/
theorem witness_squareSymmetric_posDef :
    IsSquareSymmetricPolar 0 ∧
      (polarElasticMatrix 2 1 1 0 0 0 0).PosDef ∧
      (kelvinComplianceOfTechnical 10 10 2 (1 / 5) (1 / 2) (-(1 / 2))).PosDef := by
  rw [isSquareSymmetricPolar_def]
  refine ⟨rfl, ?_, ?_⟩
  · rw [posDef_squareSymmetricPolar_iff (r0 := 1) (by norm_num)]; norm_num
  · rw [posDef_squareSymmetricTechnical_iff]; norm_num

/-- Non-vacuity witness for `R₀`-orthotropic stiffness and inverse compliance
(`T₀ = 4, T₁ = 3, R₁ = 1` giving `S` with `r₀ = r₁² / t₁`). -/
theorem witness_r0StiffnessOrthotropic_posDef :
    IsR0OrthotropicPolar 0 ∧
      (polarElasticMatrix 4 3 0 1 0 0 0).PosDef ∧
      (polarElasticMatrix (11 / 160) (1 / 40) (1 / 160) (1 / 80) 0 0 0).PosDef := by
  rw [isR0OrthotropicPolar_def]
  refine ⟨rfl, ?_, ?_⟩
  · rw [posDef_polarElasticMatrix_iff le_rfl]; norm_num
  · rw [posDef_polarElasticMatrix_iff (by norm_num)]; norm_num

/-- Non-vacuity witness for `r₀`-orthotropic compliance (`r₀ = 0`: `E₁ = 20, E₂ = 10, G₁₂ = 5,
ν₁₂ = 1/5`, satisfying `E₁ > G₁₂(1 + ν₁₂)²`). -/
theorem witness_r0ComplianceOrthotropic_posDef :
    (polarElasticMatrix 3 2 0 1 0 0 0).PosDef ∧
      (0 < (10 : ℝ) ∧ 0 < (5 : ℝ) ∧ (5 : ℝ) * (1 + (1 / 5 : ℝ)) ^ 2 < 20) := by
  constructor
  · rw [posDef_r0CompliancePolar_iff]; norm_num
  · norm_num

/-- Counterexample showing Lekhnitskii's unweighted bound `ν₁₂ + ν₂₃ + ν₃₁ < 3/2` (Eq. (6) of
`article.tex`) fails for general positive-definite orthotropic compliance matrices when `E₁ ≠ E₂`:
`E₁ = 100, E₂ = 1, E₃ = 100, ν₁₂ = 5, ν₂₁ = 1/20, ν₂₃ = ν₃₂ = ν₃₁ = ν₁₃ = 0, G = 1` gives a
symmetric, compatible, positive-definite 3D compliance matrix with `ν₁₂ + ν₂₃ + ν₃₁ = 5 ≥ 3/2`. -/
theorem eq6_lekhnitskii_counterexample :
    let m : OrthotropicModuli :=
      { eR := 100, eTheta := 1, eZ := 100, gThetaZ := 1, gRZ := 1, gRTheta := 1,
        muRTheta := 5, muThetaR := 1 / 20, muRZ := 0, muZR := 0, muThetaZ := 0, muZTheta := 0 }
    m.SatisfiesCompatibility ∧ m.complianceMatrix.PosDef ∧
      ¬ (m.muRTheta + m.muThetaZ + m.muZR < 3 / 2) := by
  dsimp only
  let m : OrthotropicModuli :=
    { eR := 100, eTheta := 1, eZ := 100, gThetaZ := 1, gRZ := 1, gRTheta := 1,
      muRTheta := 5, muThetaR := 1 / 20, muRZ := 0, muZR := 0, muThetaZ := 0, muZTheta := 0 }
  have hcomp : m.SatisfiesCompatibility := by
    rw [OrthotropicModuli.satisfiesCompatibility_iff]
    norm_num [m]
  have hpos : m.complianceMatrix.PosDef := by
    rw [OrthotropicModuli.complianceMatrix_def, posDef_orthotropicBlockMatrix_iff]
    refine ⟨?_, by norm_num [m], by norm_num [m], by norm_num [m]⟩
    rw [posDef_iff_isSylvesterPosDef3, isSylvesterPosDef3_iff]
    refine ⟨(m.normalComplianceBlock_isSymm_iff).mpr hcomp, ?_, ?_, ?_⟩
    · simp only [OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply]
      norm_num [m]
    · simp only [OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply]
      norm_num [m]
    · rw [← OrthotropicModuli.normalComplianceDet_def, m.normalComplianceDet_eq
        (by norm_num [m]) (by norm_num [m]) (by norm_num [m])]
      norm_num [m]
  refine ⟨hcomp, hpos, ?_⟩
  norm_num [m]

/-- Counterexample showing the factor-of-2 typo in the last line of Eq. (10) (and Eq. (19) line 6)
of `article.tex`: `2√2(C₁₆ + C₂₆)/(C₁₁ - C₂₂) ≠ tan 2(Φ₁ - θ)`, while the true coefficient is `√2`
(`polar_tan_angles`). Witness: `T₀ = 1, T₁ = 1, R₀ = 0, R₁ = 1, Φ₀ = 0, Φ₁ = π/8, θ = 0`. -/
theorem eq10_tan2Phi1_counterexample :
    let C := polarElasticMatrix 1 1 0 1 0 (Real.pi / 8) 0
    2 * Real.sqrt 2 * (C 0 2 + C 1 2) / (C 0 0 - C 1 1) ≠ Real.tan (2 * (Real.pi / 8 - 0)) := by
  dsimp only
  simp only [polarElasticMatrix_apply_02, polarElasticMatrix_apply_12,
    polarElasticMatrix_apply_00, polarElasticMatrix_apply_11, sub_zero, mul_zero,
    Real.sin_zero, Real.cos_zero, zero_mul, add_zero]
  have hang : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [hang, Real.tan_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  intro heq
  have hval :
      2 * Real.sqrt 2 * (Real.sqrt 2 * (0 + 2 * 1 * (Real.sqrt 2 / 2)) +
        Real.sqrt 2 * (0 + 2 * 1 * (Real.sqrt 2 / 2))) /
        (1 + 2 * 1 + 4 * 1 * (Real.sqrt 2 / 2) - (1 + 2 * 1 - 4 * 1 * (Real.sqrt 2 / 2))) = 2 := by
    calc
      _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * (2 * Real.sqrt 2) / (4 * Real.sqrt 2) := by ring
      _ = 8 * Real.sqrt 2 / (4 * Real.sqrt 2) := by rw [hsq]; ring
      _ = 2 := by field_simp [hne]; norm_num
  rw [hval] at heq
  norm_num at heq

/-- Counterexample showing the denominator-4 typo for `t₀` in Eq. (38) of `article.tex`:
for a positive-definite isotropic compliance matrix `S = polarElasticMatrix 1 1 0 0 0 0 0`
(`t₀ = 1, t₁ = 1`), `(S₁₁ - S₁₂) / 4 = 1 / 2 ≠ 1 = t₀`, whereas `(S₁₁ - S₁₂) / 2 = 1 = t₀`
(`posDef_isotropicCartesian_iff`). -/
theorem eq38_counterexample :
    let S := polarElasticMatrix 1 1 0 0 0 0 0
    S.PosDef ∧ (S 0 0 - S 0 1) / 4 ≠ 1 := by
  dsimp only
  refine ⟨(posDef_isotropicPolar_iff 1 1 0 0 0).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01]
  norm_num

end WitnessesAndErrataCounterexamples

end Papers.arxiv_2309_04512
