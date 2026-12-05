module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.FirstAssemblyMode
import Mathlib.Analysis.Real.Sqrt

/-!
# Special Parameter Locus of the First Assembly Mode (`b^2 + c^2 = 4(q₁^2 + q₂^2)`)

This module formalizes the special design-parameter locus `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0` in
Section 4.1 (*First Assembly Mode*) of Johannes Siegele and Martin Pfurner, *An Overconstrained
Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms:

1. **Resultant factorization on the special locus (`firstModeF_special_eq`,
   `firstModeF_special_eq_zero_iff`, `firstModeF_special_paper_counterexample`,
   `mode2V3_special_eq`)**:
   when `b^2 + c^2 = 4(q₁^2 + q₂^2)`, `firstModeF` factors as
   `2(b^2 + c^2)(b v₁^2 - 2 c v₁ - b)(c v₁ v₃ + b v₁ + b v₃ - c)`, so its zero locus splits into
   the quadratic branch `b v₁^2 - 2 c v₁ - b = 0` and the bilinear branch
   `c v₁ v₃ + b v₁ + b v₃ - c = 0`.
2. **Third and fourth operation modes (`specialRotPoly`, `isMotionPolynomial_specialRotPoly`,
   `firstClosure_special_modes34`)**:
   for `b ≠ 0` and `r^2 = b^2 + c^2`, setting `v₁ = (c + r) / b` and `v₄ = c / b` closes the 4RC
   chain for every `v₃ ≠ c / b` and realizes a pure rotation around an axis parallel to the third
   coordinate axis (constant vertical shift and preserved horizontal radius).
3. **Reduction of the second operation mode to a vertical Darboux motion
   (`mode2_special_reduces_to_darboux`) and four-mode parameter witness
   (`firstMode_fig1_right_witness`)**:
   on `b^2 + c^2 = 4(q₁^2 + q₂^2)`, `mode2RotPoly` becomes a real polynomial so the second
   operation mode reduces to `conjPoly (mode2DarbouxPoly b c)`, and
   `(b, c, q₁, q₂) = (√2, √2, 1, 0)` simultaneously realizes all four operation modes.

## Main declarations

* `Papers.arxiv_2307_16546.specialRotPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_specialRotPoly`
* `Papers.arxiv_2307_16546.firstModeF_special_eq`,
  `Papers.arxiv_2307_16546.firstModeF_special_eq_zero_iff`,
  `Papers.arxiv_2307_16546.firstModeF_special_paper_counterexample`,
  `Papers.arxiv_2307_16546.mode2V3_special_eq`
* `Papers.arxiv_2307_16546.firstClosure_special_modes34`,
  `Papers.arxiv_2307_16546.firstClosure_special_modes34_necessity`,
  `Papers.arxiv_2307_16546.firstClosure_special_mode2_necessity`,
  `Papers.arxiv_2307_16546.firstClosure_special_iff`,
  `Papers.arxiv_2307_16546.mode2_special_reduces_to_darboux`,
  `Papers.arxiv_2307_16546.firstMode_fig1_right_witness`

## Source correspondence

* `4rc.tex` (`arXiv:2307.16546v1`), Section 4.1:
  * Lines 404–409: `firstModeF_special_eq`, `firstModeF_special_eq_zero_iff`,
    `firstModeF_special_paper_counterexample`, `mode2V3_special_eq`,
    `firstClosure_special_mode2_necessity`.
  * Lines 409–418: `specialRotPoly`, `isMotionPolynomial_specialRotPoly`,
    `firstClosure_special_modes34`, `firstClosure_special_modes34_necessity`,
    `firstClosure_special_iff`.
  * Lines 419–430 ( right): `mode2_special_reduces_to_darboux`,
    `firstMode_fig1_right_witness`.

## Formalization notes

* `4rc.tex:407`: writes `F = (b v₁^2 - 2 c v₁ - b)(c v₁ v₃ + b v₁ + b v₃ - c)` after dividing off
  the nonzero constant factor `2(b^2 + c^2)` from Eq. `(1)` (`firstModeF_special_eq`,
  `firstModeF_special_eq_zero_iff`, `firstModeF_special_paper_counterexample`).
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion

/-! ### 1. Internal dual-quaternion and special-locus helpers -/

private lemma dqMk_eq_iff {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ} :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ = dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ ∧ a₆ = b₆ ∧ a₇ = b₇ := by
  refine ⟨fun h => ?_, fun ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => by subst_vars; rfl⟩
  have hf := congrArg (fun q => (Quaternion.dualNumberEquiv q).fst) h
  have hs := congrArg (fun q => (Quaternion.dualNumberEquiv q).snd) h
  simp only [fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hf hs
  exact ⟨congrArg QuaternionAlgebra.re hf, congrArg QuaternionAlgebra.imI hf,
    congrArg QuaternionAlgebra.imJ hf, congrArg QuaternionAlgebra.imK hf,
    congrArg QuaternionAlgebra.re hs, congrArg QuaternionAlgebra.imI hs,
    congrArg QuaternionAlgebra.imJ hs, congrArg QuaternionAlgebra.imK hs⟩

private lemma dqMk_add (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ + dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅) (a₆ + b₆) (a₇ + b₇) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

private lemma dqMk_sub (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ - dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) (a₅ - b₅) (a₆ - b₆) (a₇ - b₇) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

private lemma dqMk_smul (r a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    r • dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ =
      dqMk (r * a₀) (r * a₁) (r * a₂) (r * a₃) (r * a₄) (r * a₅) (r * a₆) (r * a₇) := by
  rw [dqMk_def, dqMk_def]
  apply QuaternionAlgebra.ext <;> apply TrivSqZeroExt.ext <;> simp
  all_goals rfl

private lemma dqMk_star (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    star (dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = dqMk a₀ (-a₁) (-a₂) (-a₃) a₄ (-a₅) (-a₆) (-a₇) := by
  rw [dqMk_def, dqMk_def]
  apply QuaternionAlgebra.ext <;> apply TrivSqZeroExt.ext <;> simp
  all_goals rfl

private lemma dqMk_mul (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃) (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂)
        (a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁) (a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ - a₁ * b₅ - a₂ * b₆ - a₃ * b₇ + a₄ * b₀ - a₅ * b₁ - a₆ * b₂ - a₇ * b₃)
        (a₀ * b₅ + a₁ * b₄ + a₂ * b₇ - a₃ * b₆ + a₄ * b₁ + a₅ * b₀ + a₆ * b₃ - a₇ * b₂)
        (a₀ * b₆ - a₁ * b₇ + a₂ * b₄ + a₃ * b₅ + a₄ * b₂ - a₅ * b₃ + a₆ * b₀ + a₇ * b₁)
        (a₀ * b₇ + a₁ * b₆ - a₂ * b₅ + a₃ * b₄ + a₄ * b₃ + a₅ * b₂ - a₆ * b₁ + a₇ * b₀) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma sq_add_sq_pos_of_or_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 := by
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

private lemma studyActAffine_smul_of_ne_zero {r : ℝ} (hr : r ≠ 0) (h : ℍ[ℝ[ε]])
    (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine (r • h) x = studyActAffine h x := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hp_fst : (Quaternion.dualNumberEquiv (r • h)).fst =
      r • (Quaternion.dualNumberEquiv h).fst := by rw [map_smul]; rfl
  have hp_snd : (Quaternion.dualNumberEquiv (r • h)).snd =
      r • (Quaternion.dualNumberEquiv h).snd := by rw [map_smul]; rfl
  set p := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  have hnsq : normSq (r • p) = r ^ 2 * normSq p := by
    rw [normSq_def', normSq_def']; simp [sq]; ring
  have hrot : rotateVec (r • p) x = r ^ 2 • rotateVec p x := by
    ext i; fin_cases i <;> simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def] <;> ring
  have hvec : ((r • p) * star (r • d) - (r • d) * star (r • p)).vecPart =
      r ^ 2 • (p * star d - d * star p).vecPart := by
    ext i; fin_cases i <;> simp [vecPart_def] <;> ring
  rw [studyActAffine_def, studyActAffine_def, hp_fst, hp_snd, hnsq, hrot, hvec, ← smul_add,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hr2]

private lemma y1Coeff_special {b c q₁ q₂ : ℝ} (hbc_ne : b ^ 2 + c ^ 2 ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) :
    y1Coeff b c q₁ q₂ = 2 * b * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2) := by
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) = b ^ 2 + c ^ 2 := by linarith
  rw [y1Coeff_def, h4q]; field_simp [hbc_ne]; linear_combination -q₁ * hspec

private lemma y2Coeff_special {b c q₁ q₂ : ℝ} (hbc_ne : b ^ 2 + c ^ 2 ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) :
    y2Coeff b c q₁ q₂ = 2 * b * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2) := by
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) = b ^ 2 + c ^ 2 := by linarith
  rw [y2Coeff_def, h4q]; field_simp [hbc_ne]; linear_combination -q₂ * hspec

private lemma eval_P1Special_mul_P2Special {b c q₁ q₂ z z₃ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (t : ℝ) :
    evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) t *
        evalPoly (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃) t =
      evalPoly (TPoly b c q₁ q₂) t := by
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  rw [evalPoly_P1SpecialPoly, evalPoly_P2SpecialPoly, evalPoly_TPoly, z1Special_def,
    z2Special_def, y1Coeff_special hbc_ne hspec, y2Coeff_special hbc_ne hspec,
    dqMk_mul, dqMk_eq_iff]
  refine ⟨by field_simp [hbc_ne]; linear_combination -(b ^ 2 + c ^ 2) * hspec,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; linear_combination -c * (b ^ 2 + c ^ 2) * hspec⟩

private noncomputable def coupDualI (b c q₁ q₂ v₁ v₃ v₄ : ℝ) : ℝ :=
  let y₁ := y1Coeff b c q₁ q₂
  let y₂ := y2Coeff b c q₁ q₂
  let t₁ := (2 * q₁ - y₁) * v₁ + y₂
  let t₂ := (2 * q₂ - y₂) * v₁ - y₁
  (t₁ * v₃ + t₂ + (v₁ ^ 2 + 1) * y₁) * v₄ +
    (t₁ - t₂ * v₃ - (v₁ ^ 2 + 1) * y₂) - (v₁ ^ 2 + 1) * (v₃ * q₁ - q₂)

private noncomputable def coupDualJ (b c q₁ q₂ v₁ v₃ v₄ : ℝ) : ℝ :=
  let y₁ := y1Coeff b c q₁ q₂
  let y₂ := y2Coeff b c q₁ q₂
  let t₁ := (2 * q₁ - y₁) * v₁ + y₂
  let t₂ := (2 * q₂ - y₂) * v₁ - y₁
  (t₂ * v₃ - t₁ + (v₁ ^ 2 + 1) * y₂) * v₄ +
    (t₂ + t₁ * v₃ + (v₁ ^ 2 + 1) * y₁) - (v₁ ^ 2 + 1) * (v₃ * q₂ + q₁)

private lemma eval_TPoly_mul_P3_mul_P4 (b c q₁ q₂ v₁ v₃ v₄ : ℝ) :
    evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ *
        evalPoly (P4Poly q₁ q₂) v₄ =
      dqMk ((v₁ ^ 2 + 1) * (v₃ * v₄ + 1)) 0 0 ((v₁ ^ 2 + 1) * (v₄ - v₃))
        ((-b * v₁ + c) * (v₃ - v₄))
        (coupDualI b c q₁ q₂ v₁ v₃ v₄) (coupDualJ b c q₁ q₂ v₁ v₃ v₄)
        ((-b * v₁ + c) * (v₃ * v₄ + 1)) := by
  rw [evalPoly_TPoly, evalPoly_P3Poly, evalPoly_P4Poly, dqMk_mul, dqMk_mul, dqMk_eq_iff]
  simp only [coupDualI, coupDualJ]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 2. Special-locus resultant factorization and vertical-axis rotation modes -/

/-- Linear motion polynomial
`2(c sRoot + (b^2 + c^2))(c t + b - (b t - c) k) - ε b^2 sRoot (b t - c + (c t + b) k)`
describing the vertical-axis rotation modes on the locus `b^2 + c^2 = 4(q₁^2 + q₂^2)`. -/
noncomputable def specialRotPoly (b c sRoot : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  C (dqMk (2 * (c * sRoot + (b ^ 2 + c ^ 2))) 0 0 0 0 0 0 0) *
      (C (dqMk c 0 0 (-b) 0 0 0 0) * X + C (dqMk b 0 0 c 0 0 0 0)) -
    C (dqMk (b ^ 2 * sRoot) 0 0 0 0 0 0 0) *
      (C (dqMk 0 0 0 0 b 0 0 c) * X + C (dqMk 0 0 0 0 (-c) 0 0 b))

/-- Explicit definition of `specialRotPoly`. -/
theorem specialRotPoly_def (b c sRoot : ℝ) :
    specialRotPoly b c sRoot =
      C (dqMk (2 * (c * sRoot + (b ^ 2 + c ^ 2))) 0 0 0 0 0 0 0) *
          (C (dqMk c 0 0 (-b) 0 0 0 0) * X + C (dqMk b 0 0 c 0 0 0 0)) -
        C (dqMk (b ^ 2 * sRoot) 0 0 0 0 0 0 0) *
          (C (dqMk 0 0 0 0 b 0 0 c) * X + C (dqMk 0 0 0 0 (-c) 0 0 b)) := by
  simp only [specialRotPoly]

@[simp, grind =] theorem evalPoly_specialRotPoly (b c sRoot t : ℝ) :
    evalPoly (specialRotPoly b c sRoot) t =
      dqMk (2 * (c * sRoot + (b ^ 2 + c ^ 2)) * (c * t + b)) 0 0
        (-2 * (c * sRoot + (b ^ 2 + c ^ 2)) * (b * t - c))
        (-b ^ 2 * sRoot * (b * t - c)) 0 0 (-b ^ 2 * sRoot * (c * t + b)) := by
  rw [specialRotPoly_def]
  simp only [evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_X, evalPoly_C,
    algebraMap_real_eq_dqMk, dqMk_mul, dqMk_add, dqMk_sub, dqMk_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- When `b^2 + c^2 = 4 * (q₁^2 + q₂^2)`, the resultant factor `firstModeF` splits into
`2 * (b^2 + c^2) * (b v₁^2 - 2 c v₁ - b) * (c v₁ v₃ + b v₁ + b v₃ - c)`. -/
theorem firstModeF_special_eq {b c q₁ q₂ : ℝ}
    (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) (v₁ v₃ : ℝ) :
    firstModeF b c q₁ q₂ v₁ v₃ =
      2 * (b ^ 2 + c ^ 2) * (b * v₁ ^ 2 - 2 * c * v₁ - b) *
        (c * v₁ * v₃ + b * v₁ + b * v₃ - c) := by
  rw [firstModeF_def]
  linear_combination (norm := ring)
    (2 * b * c * v₁ ^ 3 * v₃ + b ^ 2 * v₁ ^ 3 + 3 * b ^ 2 * v₁ ^ 2 * v₃ - c ^ 2 * v₁ ^ 3 -
      3 * c ^ 2 * v₁ ^ 2 * v₃ - 6 * b * c * v₁ ^ 2 - 6 * b * c * v₁ * v₃ - 3 * b ^ 2 * v₁ -
      b ^ 2 * v₃ + 3 * c ^ 2 * v₁ + c ^ 2 * v₃ + 2 * b * c) * (-hspec)

/-- For non-degenerate parameters `b ≠ 0 ∨ c ≠ 0` satisfying `b^2 + c^2 = 4 * (q₁^2 + q₂^2)`, the
zero locus `firstModeF b c q₁ q₂ v₁ v₃ = 0` coincides with
`(b v₁^2 - 2 c v₁ - b) * (c v₁ v₃ + b v₁ + b v₃ - c) = 0`. -/
theorem firstModeF_special_eq_zero_iff {b c q₁ q₂ : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) (v₁ v₃ : ℝ) :
    firstModeF b c q₁ q₂ v₁ v₃ = 0 ↔
      (b * v₁ ^ 2 - 2 * c * v₁ - b) * (c * v₁ * v₃ + b * v₁ + b * v₃ - c) = 0 := by
  have h2bc : 2 * (b ^ 2 + c ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc))
  rw [firstModeF_special_eq hspec, mul_assoc, mul_eq_zero_iff_left h2bc]

/-- Concrete witness at `(b, c, q₁, q₂, v₁, v₃) = (3, 4, 3 / 2, 2, 0, 0)` showing that without the
scalar factor `2(b^2 + c^2)`, `firstModeF` does not equal the unscaled product
`(b v₁^2 - 2 c v₁ - b)(c v₁ v₃ + b v₁ + b v₃ - c)` as polynomials. -/
theorem firstModeF_special_paper_counterexample :
    (3 : ℝ) ^ 2 + 4 ^ 2 = 4 * ((3 / 2 : ℝ) ^ 2 + 2 ^ 2) ∧
    firstModeF 3 4 (3 / 2) 2 0 0 ≠
      (3 * (0 : ℝ) ^ 2 - 2 * 4 * 0 - 3) * (4 * 0 * 0 + 3 * 0 + 3 * 0 - 4) := by
  rw [firstModeF_def]
  norm_num

/-- On the second factor `c v₁ v₃ + b v₁ + b v₃ - c = 0` in the special case
`b^2 + c^2 = 4(q₁^2 + q₂^2)` away from `b v₁^2 - 2 c v₁ - b = 0`, `mode2V3` simplifies to
`-(b v₁ - c) / (c v₁ + b)`. -/
theorem mode2V3_special_eq {b c q₁ q₂ v₁ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hquad : b * v₁ ^ 2 - 2 * c * v₁ - b ≠ 0) (hcv : c * v₁ + b ≠ 0) :
    mode2V3Den b c q₁ q₂ v₁ ≠ 0 ∧
      mode2V3 b c q₁ q₂ v₁ = -(b * v₁ - c) / (c * v₁ + b) ∧
      c * v₁ * mode2V3 b c q₁ q₂ v₁ + b * v₁ + b * mode2V3 b c q₁ q₂ v₁ - c = 0 := by
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  have h4q : 4 * q₁ ^ 2 + 4 * q₂ ^ 2 = b ^ 2 + c ^ 2 := by linarith
  set fac := 2 * (b ^ 2 + c ^ 2) * (b * v₁ ^ 2 - 2 * c * v₁ - b)
  have hfac_ne : fac ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hbc_ne) hquad
  have hnum_eq : mode2V3Num b c q₁ q₂ v₁ = fac * (b * v₁ - c) := by
    rw [mode2V3Num_def, h4q]; simp only [fac]; ring
  have hden_eq : mode2V3Den b c q₁ q₂ v₁ = -fac * (c * v₁ + b) := by
    rw [mode2V3Den_def, h4q]; simp only [fac]; ring
  have hden_ne : mode2V3Den b c q₁ q₂ v₁ ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (neg_ne_zero.mpr hfac_ne) hcv
  have hv3_eq : mode2V3 b c q₁ q₂ v₁ = -(b * v₁ - c) / (c * v₁ + b) := by
    rw [mode2V3_def, hnum_eq, hden_eq]; field_simp [hfac_ne, hcv]
  refine ⟨hden_ne, hv3_eq, ?_⟩
  rw [hv3_eq]; field_simp [hcv]; ring

/-- `specialRotPoly b c sRoot` is a motion polynomial for all `b, c, sRoot : ℝ`. -/
theorem isMotionPolynomial_specialRotPoly (b c sRoot : ℝ) :
    IsMotionPolynomial (specialRotPoly b c sRoot) := by
  have hfac : specialRotPoly b c sRoot =
      Polynomial.C (dqMk (2 * (c * sRoot + (b ^ 2 + c ^ 2))) 0 0 0 0 0 0 (-(b ^ 2 * sRoot))) *
        (Polynomial.C (dqMk c 0 0 (-b) 0 0 0 0) * Polynomial.X +
          Polynomial.C (dqMk b 0 0 c 0 0 0 0)) := by
    rw [specialRotPoly_def]
    apply poly_dualQuat_ext <;> apply poly_quat_ext <;>
    · simp only [primalPoly_sub, primalPoly_add, primalPoly_mul, primalPoly_X, primalPoly_C,
        dualPoly_sub, dualPoly_add, dualPoly_mul, dualPoly_X, dualPoly_C,
        fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk, rePoly_sub, rePoly_add, rePoly_mul,
        rePoly_X, rePoly_C, rePoly_zero, imIPoly_sub, imIPoly_add, imIPoly_mul, imIPoly_X,
        imIPoly_C, imIPoly_zero, imJPoly_sub, imJPoly_add, imJPoly_mul, imJPoly_X, imJPoly_C,
        imJPoly_zero, imKPoly_sub, imKPoly_add, imKPoly_mul, imKPoly_X, imKPoly_C, imKPoly_zero,
        Polynomial.C_0, Polynomial.C_neg]
      ring
  rw [hfac]
  refine IsMotionPolynomial.mul ?_ ?_
  · rw [isMotionPolynomial_C_iff, dqMk_star, dqMk_mul, dqMk_def]; simp
  · rw [isMotionPolynomial_iff_dualPoly_re_eq_zero]
    set Q := Polynomial.C (dqMk c 0 0 (-b) 0 0 0 0) * Polynomial.X +
      Polynomial.C (dqMk b 0 0 c 0 0 0 0)
    have hd : dualPoly Q = 0 := by apply poly_quat_ext <;> (ext n; simp [Q])
    have hdc : dualPoly (conjPoly Q) = 0 := by
      simp only [Q, conjPoly_add, conjPoly_mul, conjPoly_X, conjPoly_C, dqMk_star]
      apply poly_quat_ext <;> (ext n; simp)
    rw [normPoly_def, dualPoly_mul, hd, hdc]; simp

/-- Third and fourth operation modes in the special case `b^2 + c^2 = 4(q₁^2 + q₂^2)`: for
`b ≠ 0`, any signed root `r` with `r ^ 2 = b ^ 2 + c ^ 2` gives `v₁ = (c + r) / b`, `v₄ = c / b`,
and for every `v₃ ≠ c / b` closes the 4RC chain while realizing the vertical-axis rotation
`specialRotPoly b c r` (scaled by `b ^ 3`) on the coupler. -/
theorem firstClosure_special_modes34 {b c q₁ q₂ z z₃ r v₃ : ℝ}
    (hb : b ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hr : r ^ 2 = b ^ 2 + c ^ 2) (hv₃ : v₃ ≠ c / b) :
    let v₁ := (c + r) / b; let v₄ := c / b
    let τ := -(v₃ * v₄ + 1) / (v₃ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    b * v₁ ^ 2 - 2 * c * v₁ - b = 0 ∧
      FirstClosureCondition
        (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂
            (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ τ s) ∧
      b ^ 3 • couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂
            (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ =
        evalPoly (specialRotPoly b c r) v₃ ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine
          (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂
              (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄) x =
          studyActAffine (evalPoly (specialRotPoly b c r) v₃) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (studyActAffine (evalPoly (specialRotPoly b c r) v₃) x) 2 =
          x 2 + b ^ 2 * r / (c * r + (b ^ 2 + c ^ 2)) ∧
        ((studyActAffine (evalPoly (specialRotPoly b c r) v₃) x) 0) ^ 2 +
          ((studyActAffine (evalPoly (specialRotPoly b c r) v₃) x) 1) ^ 2 =
          (x 0) ^ 2 + (x 1) ^ 2) := by
  dsimp only
  set v₁ := (c + r) / b
  set v₄ := c / b
  have hbc : b ≠ 0 ∨ c ≠ 0 := Or.inl hb
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  have hcr_pos : 0 < 2 * (c * r + (b ^ 2 + c ^ 2)) := by
    have hid : 2 * (c * r + (b ^ 2 + c ^ 2)) = b ^ 2 + (c + r) ^ 2 := by linear_combination -hr
    rw [hid]; exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (sq_nonneg _)
  have hcr_ne : c * r + (b ^ 2 + c ^ 2) ≠ 0 := by linarith
  have hv34 : v₃ - v₄ ≠ 0 := sub_ne_zero.mpr hv₃
  have hbv3 : b * v₃ - c ≠ 0 := fun h => hv₃ (by rw [eq_div_iff hb]; linarith)
  have hbv3' : -c + b * v₃ ≠ 0 := fun h => hbv3 (by linarith)
  have hr3 : r ^ 3 = r * (b ^ 2 + c ^ 2) := by rw [pow_succ', hr]
  have hquad : b * v₁ ^ 2 - 2 * c * v₁ - b = 0 := by
    simp only [v₁]; field_simp [hb]; linear_combination hr
  have hcoup : b ^ 3 • couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ =
      evalPoly (specialRotPoly b c r) v₃ := by
    rw [couplerEval_def, eval_P1Special_mul_P2Special hbc hspec0 v₁, eval_TPoly_mul_P3_mul_P4,
      evalPoly_specialRotPoly, dqMk_smul, dqMk_eq_iff]
    simp only [coupDualI, coupDualJ, y1Coeff_special hbc_ne hspec0, y2Coeff_special hbc_ne hspec0,
      v₁, v₄]
    refine ⟨?_, by ring, by ring, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hb, hbc_ne]; ring_nf; rw [hr]; ring
    · field_simp [hb, hbc_ne]; ring_nf; rw [hr]; ring
    · field_simp [hb]; ring
    · field_simp [hb, hbc_ne]; ring_nf; rw [hr]; ring
    · field_simp [hb, hbc_ne]; ring_nf; rw [hr]; ring
    · field_simp [hb]; ring
  have hb3_ne : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
  have hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄
        (-(v₃ * v₄ + 1) / (v₃ - v₄)) (-(b * v₁ - c) / (v₁ ^ 2 + 1))) := by
    have hcoup_inv : couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ =
        (b ^ 3)⁻¹ • evalPoly (specialRotPoly b c r) v₃ := by
      rw [← hcoup, inv_smul_smul₀ hb3_ne]
    rw [chainEval_def, hcoup_inv, evalPoly_specialRotPoly, cJointElem_eq_dqMk, dqMk_smul,
      dqMk_mul, firstClosureCondition_iff_exists_algebraMap]
    refine ⟨-(b ^ 3)⁻¹ * (2 * (c * r + (b ^ 2 + c ^ 2)) * (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) /
        (b * (v₃ - v₄))), ?_⟩
    rw [algebraMap_real_eq_dqMk, dqMk_eq_iff]
    have hv1_num : (c + r) ^ 2 + b ^ 2 ≠ 0 := by positivity
    simp only [v₁, v₄]
    refine ⟨by field_simp [hb, hv34, hv1_num, hbv3, hbv3']; ring,
      by ring, by ring,
      by field_simp [hb, hv34, hv1_num, hbv3, hbv3']; ring,
      by field_simp [hb, hv34, hv1_num, hbv3, hbv3']; ring,
      by ring, by ring,
      by field_simp [hb, hv34, hv1_num, hbv3, hbv3']; ring_nf; rw [hr3]; ring⟩
  refine ⟨hquad, hC, hcoup, fun x => ?_, fun x => ?_⟩
  · rw [← hcoup]; exact (studyActAffine_smul_of_ne_zero hb3_ne _ x).symm
  · set h := evalPoly (specialRotPoly b c r) v₃
    have hv3_ne : v₃ ^ 2 + 1 ≠ 0 := by positivity
    have hnsq : normSq (Quaternion.dualNumberEquiv h).fst =
        4 * (c * r + (b ^ 2 + c ^ 2)) ^ 2 * (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) := by
      rw [normSq_def', show h = evalPoly (specialRotPoly b c r) v₃ from rfl,
        evalPoly_specialRotPoly, fst_dualNumberEquiv_dqMk]
      ring
    have hact : studyActAffine h x =
        !₂[(((c * v₃ + b) ^ 2 - (b * v₃ - c) ^ 2) * x 0 +
              2 * (c * v₃ + b) * (b * v₃ - c) * x 1) / ((b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1)),
           (-2 * (c * v₃ + b) * (b * v₃ - c) * x 0 +
              ((c * v₃ + b) ^ 2 - (b * v₃ - c) ^ 2) * x 1) / ((b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1)),
           x 2 + b ^ 2 * r / (c * r + (b ^ 2 + c ^ 2))] := by
      rw [studyActAffine_def, hnsq]
      ext i
      fin_cases i <;>
        simp [h, evalPoly_specialRotPoly, rotateVec_def, vecPart_def, ofVec_def, mkVec_def] <;>
        field_simp [hcr_ne, hbc_ne, hv3_ne] <;> ring
    rw [hact]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    refine ⟨rfl, ?_⟩
    field_simp [hbc_ne, hv3_ne]; ring

private lemma special_dual_UV_eq_zero {b c q₁ q₂ z z₃ v₁ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ τ s)) :
    -b ^ 2 * v₁ ^ 2 * v₃ + 2 * b ^ 2 * v₁ ^ 2 * v₄ + b ^ 2 * v₃ - 2 * b * c * v₁ ^ 2 +
        2 * b * c * v₁ * v₃ - 2 * b * c * v₁ * v₄ + 2 * b * c * v₃ * v₄ - c ^ 2 * v₁ ^ 2 * v₃ +
        2 * c ^ 2 * v₁ * v₃ * v₄ + 2 * c ^ 2 * v₁ - c ^ 2 * v₃ = 0 ∧
      b ^ 2 * v₁ ^ 2 - 2 * b ^ 2 * v₃ * v₄ - b ^ 2 + 2 * b * c * v₁ ^ 2 * v₄ -
        2 * b * c * v₁ * v₃ * v₄ - 2 * b * c * v₁ + 2 * b * c * v₃ - c ^ 2 * v₁ ^ 2 +
        2 * c ^ 2 * v₁ * v₃ - 2 * c ^ 2 * v₁ * v₄ - c ^ 2 = 0 := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq1 : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := by linarith
  have hq2 : q₂ ^ 2 + q₁ ^ 2 ≠ 0 := by linarith
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  rw [chainEval_def, couplerEval_def, eval_P1Special_mul_P2Special hbc hspec0 v₁,
    eval_TPoly_mul_P3_mul_P4, cJointElem_eq_dqMk, dqMk_mul, firstClosureCondition_iff,
    fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hC
  rcases hC with ⟨-, -, -, -, hdi, hdj, -⟩
  dsimp only at hdi hdj
  set di := coupDualI b c q₁ q₂ v₁ v₃ v₄
  set dj := coupDualJ b c q₁ q₂ v₁ v₃ v₄
  have hdi0 : di = 0 := by
    have hsq_ij : (di ^ 2 + dj ^ 2) * (τ ^ 2 + 1) = 0 := by
      calc (di ^ 2 + dj ^ 2) * (τ ^ 2 + 1) = (di * τ - dj) ^ 2 + (dj * τ + di) ^ 2 := by ring
        _ = 0 := by
          rw [show di * τ - dj = 0 by linear_combination hdi,
            show dj * τ + di = 0 by linear_combination hdj]; ring
    have : (0 : ℝ) < τ ^ 2 + 1 := by positivity
    nlinarith [sq_nonneg di, sq_nonneg dj]
  have hdj0 : dj = 0 := by linear_combination -hdi + τ * hdi0
  have hU_gen : 4 * (q₁ * di + q₂ * dj) =
      ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          2 * (4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ * v₃) * v₄ -
        ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          2 * (4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) * v₃ := by
    simp only [di, dj, coupDualI, coupDualJ, y1Coeff_def, y2Coeff_def]
    field_simp [hq1, hq2]; ring
  have hV_gen : 4 * (-q₂ * di + q₁ * dj) =
      ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          2 * (4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁) * v₄ +
        ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          2 * (4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ * v₃) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) := by
    simp only [di, dj, coupDualI, coupDualJ, y1Coeff_def, y2Coeff_def]
    field_simp [hq1, hq2]; ring
  rw [← hspec, hdi0, hdj0] at hU_gen hV_gen
  exact ⟨by linear_combination -hU_gen, by linear_combination -hV_gen⟩

/-- Necessity on the quadratic factor `b v₁^2 - 2 c v₁ - b = 0` when `b^2 + c^2 = 4(q₁^2 + q₂^2)`
(`b ≠ 0 ∨ c ≠ 0`): `FirstClosureCondition` forces `v₁ = v₂`, `b ≠ 0`,
`(b v₁ - c)^2 = b^2 + c^2` (`v₁ = (c ± √(b^2 + c^2)) / b`), `v₄ = c / b`, and `v₃ ≠ c / b`. -/
theorem firstClosure_special_modes34_necessity {b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hquad : b * v₁ ^ 2 - 2 * c * v₁ - b = 0)
    (hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ b ≠ 0 ∧ (b * v₁ - c) ^ 2 = b ^ 2 + c ^ 2 ∧
      (v₁ = (c + Real.sqrt (b ^ 2 + c ^ 2)) / b ∨ v₁ = (c - Real.sqrt (b ^ 2 + c ^ 2)) / b) ∧
      v₄ = c / b ∧ v₃ ≠ c / b ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧
      s = -(b * v₁ - c) / (v₁ ^ 2 + 1) := by
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  obtain ⟨hv12, hv34, htau, hs, -⟩ := firstClosure_elimination_special hbc hspec0 hC
  have hC' := hC; rw [← hv12] at hC'
  obtain ⟨hUs, hVs⟩ := special_dual_UV_eq_zero hbc hspec hC'
  have hb : b ≠ 0 := by
    intro hb0
    have hc : c ≠ 0 := hbc.resolve_left (not_not.mpr hb0)
    have hv10 : v₁ = 0 := by
      have h0 : -2 * c * v₁ = 0 := by rw [hb0] at hquad; linarith
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hc)
    rw [hb0, hv10] at hVs
    exact pow_ne_zero 2 hc (by linarith)
  have hr_sq : (b * v₁ - c) ^ 2 = b ^ 2 + c ^ 2 := by linear_combination b * hquad
  have hroots :
      v₁ = (c + Real.sqrt (b ^ 2 + c ^ 2)) / b ∨ v₁ = (c - Real.sqrt (b ^ 2 + c ^ 2)) / b := by
    have hsq_eq : (b * v₁ - c) ^ 2 = (Real.sqrt (b ^ 2 + c ^ 2)) ^ 2 := by
      rw [hr_sq, Real.sq_sqrt (by positivity)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · left; rw [eq_div_iff hb]; linarith
    · right; rw [eq_div_iff hb]; linarith
  have hbcv1 : b + c * v₁ ≠ 0 := by
    intro h0
    have hcontra : b * (v₁ ^ 2 + 1) = 0 := by linear_combination hquad + 2 * h0
    exact mul_ne_zero hb (by positivity) hcontra
  have hfacU : 2 * (b * v₄ - c) * (b + c * v₁) * (b + c * v₃) = 0 := by
    linear_combination (norm := ring)
      b * hUs - (-b ^ 2 * v₃ + 2 * b ^ 2 * v₄ - 2 * b * c - c ^ 2 * v₃) * hquad
  have hfacV : 2 * (b * v₄ - c) * (b + c * v₁) * (-b * v₃ + c) = 0 := by
    linear_combination (norm := ring) b * hVs - (b ^ 2 + 2 * b * c * v₄ - c ^ 2) * hquad
  have hbv4 : b * v₄ - c = 0 := by
    have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
    have hv3_pos : 0 < (b + c * v₃) ^ 2 + (-b * v₃ + c) ^ 2 := by
      have hid : (b + c * v₃) ^ 2 + (-b * v₃ + c) ^ 2 = (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) := by ring
      rw [hid]; positivity
    have hsq0 : 4 * (b + c * v₁) ^ 2 * ((b + c * v₃) ^ 2 + (-b * v₃ + c) ^ 2) *
        (b * v₄ - c) ^ 2 = 0 := by
      calc 4 * (b + c * v₁) ^ 2 * ((b + c * v₃) ^ 2 + (-b * v₃ + c) ^ 2) * (b * v₄ - c) ^ 2
          = (2 * (b * v₄ - c) * (b + c * v₁) * (b + c * v₃)) ^ 2 +
            (2 * (b * v₄ - c) * (b + c * v₁) * (-b * v₃ + c)) ^ 2 := by ring
        _ = 0 := by rw [hfacU, hfacV]; ring
    have hpos_coef : 0 < 4 * (b + c * v₁) ^ 2 * ((b + c * v₃) ^ 2 + (-b * v₃ + c) ^ 2) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hbcv1)) hv3_pos
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hpos_coef.ne')
  have hv4 : v₄ = c / b := by rw [eq_div_iff hb]; linarith
  exact ⟨hv12, hb, hr_sq, hroots, hv4, hv4 ▸ hv34, htau, hs⟩

/-- Necessity on the Mode 2 branch (`v₁ ≠ v₃` and `b v₁^2 - 2 c v₁ - b ≠ 0`) when
`b^2 + c^2 = 4(q₁^2 + q₂^2)` (`b ≠ 0 ∨ c ≠ 0`): `FirstClosureCondition` forces `v₁ = v₂`,
`c * v₁ + b ≠ 0`, `b * v₁ - c ≠ 0`, `mode2V3Den b c q₁ q₂ v₁ ≠ 0`,
`v₃ = -(b * v₁ - c) / (c * v₁ + b) = mode2V3 b c q₁ q₂ v₁`, and `v₄ = mode2V4 b c v₁`. -/
theorem firstClosure_special_mode2_necessity {b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hne13 : v₁ ≠ v₃) (hquad : b * v₁ ^ 2 - 2 * c * v₁ - b ≠ 0)
    (hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ c * v₁ + b ≠ 0 ∧ b * v₁ - c ≠ 0 ∧ mode2V3Den b c q₁ q₂ v₁ ≠ 0 ∧
      v₃ = -(b * v₁ - c) / (c * v₁ + b) ∧ v₃ = mode2V3 b c q₁ q₂ v₁ ∧ v₄ = mode2V4 b c v₁ ∧
      v₃ ≠ v₄ ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1) := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  obtain ⟨hv12, hv34, htau, hs, hres⟩ := firstClosure_elimination_special hbc hspec0 hC
  have hF : firstModeF b c q₁ q₂ v₁ v₃ = 0 :=
    (mul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hne13)
  have hQ2 : c * v₁ * v₃ + b * v₁ + b * v₃ - c = 0 :=
    (mul_eq_zero.mp ((firstModeF_special_eq_zero_iff hbc hspec v₁ v₃).mp hF)).resolve_left hquad
  have hcv : c * v₁ + b ≠ 0 := by
    intro h0
    have hcontra : (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) = 0 := by
      linear_combination (norm := ring)
        (b * v₁ - c) * hQ2 + ((c * v₁ + b) - (b * v₁ - c) * v₃) * h0
    have : 0 < (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) := by positivity
    linarith
  have hv3_rat : v₃ = -(b * v₁ - c) / (c * v₁ + b) := by
    rw [eq_div_iff hcv]; linarith [hQ2]
  obtain ⟨hden, hv3_eq, -⟩ := mode2V3_special_eq hbc hspec hquad hcv
  have hv3_m2 : v₃ = mode2V3 b c q₁ q₂ v₁ := hv3_rat.trans hv3_eq.symm
  have hC' := hC; rw [← hv12] at hC'
  obtain ⟨-, hVs⟩ := special_dual_UV_eq_zero hbc hspec hC'
  set L₄ := 2 * (c * v₁ + b) * (b * v₁ - c) * v₄ +
    (b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c)
  have hcv_L4 : (c * v₁ + b) * L₄ = 0 := by
    simp only [L₄]
    linear_combination (norm := ring)
      (c * v₁ + b) * hVs -
        (-2 * b ^ 2 * v₄ - 2 * b * c * v₁ * v₄ + 2 * b * c + 2 * c ^ 2 * v₁) * hQ2
  have hL4 : L₄ = 0 := (mul_eq_zero.mp hcv_L4).resolve_left hcv
  have hbv : b * v₁ - c ≠ 0 := by
    intro h0
    have hcontra : (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) = 0 := by
      linear_combination (norm := ring) -hL4 + 2 * (b * v₁ - c + (c * v₁ + b) * v₄) * h0
    have : 0 < (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) := by positivity
    linarith
  have hv4 : v₄ = mode2V4 b c v₁ := by
    rw [mode2V4_def, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hcv) hbv)]
    linarith [hL4]
  exact ⟨hv12, hcv, hbv, hden, hv3_rat, hv3_m2, hv4, hv34, htau, hs⟩

/-- Complete classification of `FirstClosureCondition` on the special locus
`b^2 + c^2 = 4(q₁^2 + q₂^2)` (`b ≠ 0 ∨ c ≠ 0`) into Mode 1 (initial vertical Darboux motion),
Mode 2 (second vertical Darboux motion), and Modes 3 & 4 (vertical-axis rotations). -/
theorem firstClosure_special_iff {b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) ↔
      (v₁ = v₂ ∧ v₃ = v₁ ∧ v₁ ≠ 0 ∧ v₄ = (v₁ ^ 2 - 1) / (2 * v₁) ∧
        τ = -(v₁ * v₄ + 1) / (v₁ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1)) ∨
      (v₁ = v₂ ∧ b * v₁ ^ 2 - 2 * c * v₁ - b ≠ 0 ∧ c * v₁ + b ≠ 0 ∧ b * v₁ - c ≠ 0 ∧
        v₃ = -(b * v₁ - c) / (c * v₁ + b) ∧ v₄ = mode2V4 b c v₁ ∧ v₃ ≠ v₄ ∧
        τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1)) ∨
      (v₁ = v₂ ∧ b * v₁ ^ 2 - 2 * c * v₁ - b = 0 ∧ b ≠ 0 ∧ (b * v₁ - c) ^ 2 = b ^ 2 + c ^ 2 ∧
        v₄ = c / b ∧ v₃ ≠ c / b ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧
        s = -(b * v₁ - c) / (v₁ ^ 2 + 1)) := by
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  constructor
  · intro hC
    by_cases h13 : v₃ = v₁
    · subst h13
      obtain ⟨hv12, -, htau, hs, -⟩ := firstClosure_elimination_special hbc hspec0 hC
      obtain ⟨hv1, hv4⟩ := firstClosure_mode1_v4_special hbc hspec0 hC
      exact Or.inl ⟨hv12, rfl, hv1, hv4, htau, hs⟩
    · by_cases hquad : b * v₁ ^ 2 - 2 * c * v₁ - b = 0
      · obtain ⟨hv12, hb, hrsq, -, hv4, hv3c, htau, hs⟩ :=
          firstClosure_special_modes34_necessity hbc hspec hquad hC
        exact Or.inr (Or.inr ⟨hv12, hquad, hb, hrsq, hv4, hv3c, htau, hs⟩)
      · obtain ⟨hv12, hcv, hbv, -, hv3_rat, -, hv4, hv34, htau, hs⟩ :=
          firstClosure_special_mode2_necessity hbc hspec (Ne.symm h13) hquad hC
        exact Or.inr (Or.inl ⟨hv12, hquad, hcv, hbv, hv3_rat, hv4, hv34, htau, hs⟩)
  · rintro (⟨rfl, rfl, hv1, rfl, rfl, rfl⟩ |
        ⟨rfl, hquad, hcv, hbv, hv3, hv4, hv34, rfl, rfl⟩ |
        ⟨rfl, -, hb, hrsq, rfl, hv3c, rfl, rfl⟩)
    · exact (firstMode_darboux_special hbc hspec0 hv1).2.1
    · obtain ⟨hden, hv3_eq, -⟩ := mode2V3_special_eq hbc hspec hquad hcv
      have hv3_m2 : v₃ = mode2V3 b c q₁ q₂ v₁ := hv3.trans hv3_eq.symm
      subst hv3_m2 hv4
      exact (firstMode_secondSolution_special hbc hspec0 hden hcv hbv hv34).2.1
    · have hv1_eq : (c + (b * v₁ - c)) / b = v₁ := by field_simp [hb]; ring
      have h34 := (firstClosure_special_modes34 (z := z) (z₃ := z₃) hb hspec hrsq hv3c).2.1
      rwa [hv1_eq] at h34

/-- In the special case `b^2 + c^2 = 4 * (q₁^2 + q₂^2)`, `mode2RotPoly` simplifies to the real
polynomial `-(b X^2 - 2 c X - b) * 2 (b^2 + c^2)`, so the second operation mode reduces to the
vertical Darboux motion `conjPoly (mode2DarbouxPoly b c)`. -/
theorem mode2_special_reduces_to_darboux {b c q₁ q₂ : ℝ}
    (hspec : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    mode2RotPoly b c q₁ q₂ =
      (-(Polynomial.C b * Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X -
          Polynomial.C b) *
        Polynomial.C (2 * (b ^ 2 + c ^ 2))).map (algebraMap ℝ ℍ[ℝ[ε]]) ∧
      ∀ {z z₃ v₁ : ℝ}, (b ≠ 0 ∨ c ≠ 0) → b * v₁ ^ 2 - 2 * c * v₁ - b ≠ 0 →
        c * v₁ + b ≠ 0 → b * v₁ - c ≠ 0 → mode2V3 b c q₁ q₂ v₁ ≠ mode2V4 b c v₁ →
        ∀ x : EuclideanSpace ℝ (Fin 3),
          studyActAffine
            (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
              (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
              (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁)) x =
            studyActAffine (evalPoly (conjPoly (mode2DarbouxPoly b c)) v₁) x := by
  have hspec0 : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by linarith
  have h4q : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 = 2 * (b ^ 2 + c ^ 2) := by linarith
  have hrot_real : mode2RotPoly b c q₁ q₂ =
      (-(Polynomial.C b * Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X -
          Polynomial.C b) * Polynomial.C (2 * (b ^ 2 + c ^ 2))).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
    rw [mode2RotPoly_def, hspec0, h4q]
    apply poly_dualQuat_ext
    · apply poly_quat_ext <;>
      · simp only [sq, primalPoly_map_algebraMap, primalPoly_add, primalPoly_sub, primalPoly_neg,
          primalPoly_mul, primalPoly_X, primalPoly_C, fst_dualNumberEquiv_dqMk,
          rePoly_map_algebraMap, imIPoly_map_algebraMap, imJPoly_map_algebraMap,
          imKPoly_map_algebraMap, rePoly_add, rePoly_sub, rePoly_neg, rePoly_mul, rePoly_X,
          rePoly_C, imIPoly_add, imIPoly_sub, imIPoly_neg, imIPoly_mul, imIPoly_X, imIPoly_C,
          imJPoly_add, imJPoly_sub, imJPoly_neg, imJPoly_mul, imJPoly_X, imJPoly_C,
          imKPoly_add, imKPoly_sub, imKPoly_neg, imKPoly_mul, imKPoly_X, imKPoly_C,
          Polynomial.C_0]
        ring
    · rw [dualPoly_map_algebraMap]; apply poly_quat_ext <;> (ext n; simp [sq])
  refine ⟨hrot_real, fun {z z₃ v₁} hbc hquad hcv hbv hne x => ?_⟩
  obtain ⟨hden, -, -⟩ := mode2V3_special_eq hbc hspec hquad hcv
  obtain ⟨-, -, -, hact⟩ :=
    firstMode_secondSolution_special (z := z) (z₃ := z₃) hbc hspec0 hden hcv hbv hne
  rw [hact x, hrot_real, evalPoly_map_algebraMap]
  set r := (-(Polynomial.C b * Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X -
    Polynomial.C b) * Polynomial.C (2 * (b ^ 2 + c ^ 2))).eval v₁
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hr_ne : r ≠ 0 := by
    rw [show r = -(b * v₁ ^ 2 - 2 * c * v₁ - b) * (2 * (b ^ 2 + c ^ 2)) by simp [r]]
    exact mul_ne_zero (neg_ne_zero.mpr hquad) (by positivity)
  have hstar_scale : star (evalPoly (mode2DarbouxPoly b c) v₁ * algebraMap ℝ ℍ[ℝ[ε]] r) =
      r • evalPoly (conjPoly (mode2DarbouxPoly b c)) v₁ := by
    rw [evalPoly_conjPoly, evalPoly_mode2DarbouxPoly, algebraMap_real_eq_dqMk, dqMk_mul,
      dqMk_star, dqMk_star, dqMk_smul, dqMk_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [hstar_scale]; exact studyActAffine_smul_of_ne_zero hr_ne _ x

/-- Concrete non-vacuity witness for the special mechanism `(b, c, q₁, q₂, z, z₃) =
(√2, √2, 1, 0, 0, 0)`, confirming simultaneous realization of all four operation modes. -/
theorem firstMode_fig1_right_witness :
    let b := Real.sqrt 2; let c := Real.sqrt 2
    b ^ 2 + c ^ 2 = 4 * ((1 : ℝ) ^ 2 + 0 ^ 2) ∧
      FirstClosureCondition (chainEval (P1SpecialPoly b c 1 0 0 0)
        (P2SpecialPoly b c 1 0 (z1Special b c 1 0 0) (z2Special b c 1 0 0) 0)
        (P3Poly b c 1 0) (P4Poly 1 0) 3 3 3 ((3 ^ 2 - 1) / (2 * 3))
        (-(3 * ((3 ^ 2 - 1) / (2 * 3)) + 1) / (3 - (3 ^ 2 - 1) / (2 * 3)))
        (-(b * 3 - c) / (3 ^ 2 + 1))) ∧
      FirstClosureCondition (chainEval (P1SpecialPoly b c 1 0 0 0)
        (P2SpecialPoly b c 1 0 (z1Special b c 1 0 0) (z2Special b c 1 0 0) 0)
        (P3Poly b c 1 0) (P4Poly 1 0) 3 3 (mode2V3 b c 1 0 3) (mode2V4 b c 3)
        (-(mode2V3 b c 1 0 3 * mode2V4 b c 3 + 1) / (mode2V3 b c 1 0 3 - mode2V4 b c 3))
        (-(b * 3 - c) / (3 ^ 2 + 1))) ∧
      FirstClosureCondition (chainEval (P1SpecialPoly b c 1 0 0 0)
        (P2SpecialPoly b c 1 0 (z1Special b c 1 0 0) (z2Special b c 1 0 0) 0)
        (P3Poly b c 1 0) (P4Poly 1 0) ((c + 2) / b) ((c + 2) / b) 0 (c / b)
        (-(0 * (c / b) + 1) / (0 - c / b))
        (-(b * ((c + 2) / b) - c) / (((c + 2) / b) ^ 2 + 1))) ∧
      FirstClosureCondition (chainEval (P1SpecialPoly b c 1 0 0 0)
        (P2SpecialPoly b c 1 0 (z1Special b c 1 0 0) (z2Special b c 1 0 0) 0)
        (P3Poly b c 1 0) (P4Poly 1 0) ((c + (-2)) / b) ((c + (-2)) / b) 0 (c / b)
        (-(0 * (c / b) + 1) / (0 - c / b))
        (-(b * ((c + (-2)) / b) - c) / (((c + (-2)) / b) ^ 2 + 1))) := by
  dsimp only; set s2 := Real.sqrt 2
  have hs2_ne : s2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspec : s2 ^ 2 + s2 ^ 2 = 4 * ((1 : ℝ) ^ 2 + 0 ^ 2) := by rw [hs2_sq]; norm_num
  have hspec0 : s2 ^ 2 + s2 ^ 2 - 4 * 1 ^ 2 - 4 * 0 ^ 2 = 0 := by linarith
  have hbc : s2 ≠ 0 ∨ s2 ≠ 0 := Or.inl hs2_ne
  have hquad : s2 * 3 ^ 2 - 2 * s2 * 3 - s2 ≠ 0 := fun h0 => hs2_ne (by linarith)
  have hcv : s2 * 3 + s2 ≠ 0 := fun h0 => hs2_ne (by linarith)
  have hbv : s2 * 3 - s2 ≠ 0 := fun h0 => hs2_ne (by linarith)
  obtain ⟨hden, hv3_eq, -⟩ := mode2V3_special_eq hbc hspec hquad hcv
  have hne : mode2V3 s2 s2 1 0 3 ≠ mode2V4 s2 s2 3 := by
    rw [hv3_eq, mode2V4_def]; intro heq
    have hclear : -(s2 * 3 - s2) * (2 * (s2 * 3 + s2) * (s2 * 3 - s2)) =
        -((s2 * 3 + s2 * 3 + s2 - s2) * (s2 * 3 - s2 * 3 - s2 - s2)) * (s2 * 3 + s2) := by
      field_simp [hcv, hbv] at heq; linarith
    exact pow_ne_zero 3 hs2_ne (by linarith [show s2 ^ 3 * (-80) = 0 by linear_combination hclear])
  have hv3_ne : (0 : ℝ) ≠ s2 / s2 := by rw [div_self hs2_ne]; norm_num
  exact ⟨hspec, (firstMode_darboux_special hbc hspec0 (by norm_num)).2.1,
    (firstMode_secondSolution_special hbc hspec0 hden hcv hbv hne).2.1,
    (firstClosure_special_modes34 hs2_ne hspec (by rw [hs2_sq]; norm_num) hv3_ne).2.1,
    (firstClosure_special_modes34 hs2_ne hspec (by rw [hs2_sq]; norm_num) hv3_ne).2.1⟩

end Papers.arxiv_2307_16546
