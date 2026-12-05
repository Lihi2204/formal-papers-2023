module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Basic
public import Papers.arxiv_2311_01611.PolygonalObservables

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circumference Geometry, EICG Regimes, Discrepancy, and Non-Vacuity

This module formalizes Section 3 of Sandeep Kumar, *Pseudorandomness of the Schrödinger map
equation* (`arXiv:2311.01611v1`), under standard Lean axioms, building on
`Papers.«arxiv-2311.01611».PolygonalObservables` and `PaperLib.NumberTheory.Discrepancy.Basic`:

1. **Circumference geometry and conserved-radius positivity**: every Minkowski observable
   (`planarMinkowskiZ`, `hhpZ`, `chpZ`) lies on the circle with center $i \cosh^2 \rho_q$ and
   radius $\sinh^2 \rho_q$, every Euclidean observable `ehpZ` lies on the circle with center
   $i \cos^2 \rho_q$ and radius $\sin^2 \rho_q$, and these radii are strictly positive for
   Banica--Vega conserved angles/rapidities.
2. **Euler totient cardinality and optimality on the circumference**: under
   `IsMaximalCornerIndex q m` with nonzero radius, each observable family attains exactly
   $\varphi(q)$ distinct complex values over `coprimeNumerators q`, and strictly fewer than
   $\varphi(q)$ when $q > 2$ and coprimality fails.
3. **Canonical observables, three-regime EICG, compound CRT, and star discrepancy**:
   `planarMinkowskiZCanon`, `hhpZCanon`, `chpZCanon`, and `ehpZCanon`, the three EICG regimes
   ($q$ odd prime, $q = 2 q'$, $q = 2^\omega$), compound CRT circumference observables, and an
   explicit bridge to `NumberTheory.Discrepancy.linfStarDiscrepancy` yielding normalized 1D star
   discrepancy at most $1 / q$.
4. **Formalization note counterexamples and joint non-vacuity**: genuine evolved-polygon
witnesses for
   the Theorem 1 and Section 3 discrepancies together with a unified intended-domain
   non-vacuity theorem across all residue classes of $q \bmod 4$.

## Main declarations

* `Papers.«arxiv-2311.01611».norm_planarMinkowskiZ_sub_center`,
  `Papers.«arxiv-2311.01611».norm_hhpZ_sub_center`,
  `Papers.«arxiv-2311.01611».norm_chpZ_sub_center`,
  `Papers.«arxiv-2311.01611».norm_ehpZ_sub_center`,
  `Papers.«arxiv-2311.01611».circumference_radii_pos_of_conserved`
* `Papers.«arxiv-2311.01611».card_image_planarMinkowskiZ_eq_totient`,
  `Papers.«arxiv-2311.01611».card_image_hhpZ_eq_totient`,
  `Papers.«arxiv-2311.01611».card_image_chpZ_eq_totient`,
  `Papers.«arxiv-2311.01611».card_image_ehpZ_eq_totient`
* `Papers.«arxiv-2311.01611».planarMinkowskiZCanon`, `Papers.«arxiv-2311.01611».hhpZCanon`,
  `Papers.«arxiv-2311.01611».chpZCanon`, `Papers.«arxiv-2311.01611».ehpZCanon`,
  `Papers.«arxiv-2311.01611».canon_eicg_odd_prime`,
  `Papers.«arxiv-2311.01611».canon_eicg_two_mul_odd_prime`,
  `Papers.«arxiv-2311.01611».canon_eicg_two_pow`
* `Papers.«arxiv-2311.01611».compoundEicgMinkowskiZ`,
  `Papers.«arxiv-2311.01611».compoundEicgEuclidZ`,
  `Papers.«arxiv-2311.01611».card_image_compoundEicgMinkowskiZ`,
  `Papers.«arxiv-2311.01611».card_image_compoundEicgEuclidZ`,
  `Papers.«arxiv-2311.01611».eicgPointSet`,
  `Papers.«arxiv-2311.01611».linfStarDiscrepancy_eicgPointSet_le_one`,
  `Papers.«arxiv-2311.01611».linfStarDiscrepancy_eicgPointSet_div_le_inv`
* `Papers.«arxiv-2311.01611».erratum_mainresult_mod_four_zero_counterexample`,
  `Papers.«arxiv-2311.01611».erratum_odd_mod_four_three_witness`,
  `Papers.«arxiv-2311.01611».erratum_even_torsion_offset_counterexample`,
  `Papers.«arxiv-2311.01611».joint_nonvacuity_polygonal_pseudorandomness`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Sections 2--3 (Theorem 1, EICG regimes,
  and circumference pseudorandomness).
-/

public section

namespace Papers.arxiv_2311_01611

open Complex Finset
open scoped Real Function

/-! ### Section 1: Circumference Geometry and Non-Degenerate Conserved Radii -/

private lemma minkowski_polar (ρ θ : ℝ) :
    ((Real.sinh ρ ^ 2 * Real.sin θ : ℝ) : ℂ) +
        Complex.I * ((Real.cosh ρ ^ 2 + Real.sinh ρ ^ 2 * Real.cos θ : ℝ) : ℂ) =
      Complex.I * (Real.cosh ρ : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ : ℂ) ^ 2 * Complex.exp (-(Complex.I * (θ : ℂ))) := by
  have hneg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [ofReal_neg]; ring
  have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - Complex.I * Real.sin θ := by
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hexp]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma euclid_polar (ρ θ : ℝ) :
    ((Real.sin ρ ^ 2 * Real.sin θ : ℝ) : ℂ) +
        Complex.I * ((Real.cos ρ ^ 2 - Real.sin ρ ^ 2 * Real.cos θ : ℝ) : ℂ) =
      Complex.I * (Real.cos ρ : ℂ) ^ 2 -
        Complex.I * (Real.sin ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * Real.sin θ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]; ring
  rw [hexp]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma norm_minkowski_frame_sub_center (r γ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (p : ℤ) (q : ℕ) (m : ℤ) :
    let T := minkowskiEvolvedTangent r γ ρ_q F₀ p q
    ‖(minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) : ℂ) +
        Complex.I * (minkowskiDot (T m) (T (m + 2)) : ℂ) -
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2‖ =
      Real.sinh ρ_q ^ 2 := by
  intro T
  let Δ : ℝ := evolvedActiveAngle r γ p q (m + 1) - evolvedActiveAngle r γ p q m
  have htr : minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) =
      Real.sinh ρ_q ^ 2 * Real.sin Δ := by
    simpa only [T, minkowskiEvolvedTangent_def] using
      minkowskiTripleProduct_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  have hdt : minkowskiDot (T m) (T (m + 2)) =
      Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 * Real.cos Δ := by
    simpa only [T, minkowskiEvolvedTangent_def] using
      minkowskiDot_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  rw [htr, hdt, minkowski_polar ρ_q Δ, add_sub_cancel_left]
  have hneg : -(Complex.I * (Δ : ℂ)) = ((-Δ : ℝ) : ℂ) * Complex.I := by
    rw [ofReal_neg]; ring
  rw [hneg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Every planar Minkowski observable `planarMinkowskiZ` lies on the circle in $\mathbb{C}$ with
center $i\cosh^2 \rho_q$ and radius $\sinh^2 \rho_q$. -/
theorem norm_planarMinkowskiZ_sub_center (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (q : ℕ) (m p : ℤ) :
    ‖planarMinkowskiZ l ρ_q F₀ q m p - Complex.I * (Real.cosh ρ_q : ℂ) ^ 2‖ =
      Real.sinh ρ_q ^ 2 := by
  rw [planarMinkowskiZ_def, planarMinkowskiX_def, planarMinkowskiY_def]
  exact norm_minkowski_frame_sub_center l 0 ρ_q hF₀ p q m

/-- Every hyperbolic helical polygon observable `hhpZ` lies on the circle in $\mathbb{C}$ with
center $i\cosh^2 \rho_q$ and radius $\sinh^2 \rho_q$. -/
theorem norm_hhpZ_sub_center (l θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (q : ℕ) (m p : ℤ) :
    ‖hhpZ l θ₀ ρ_q F₀ q m p - Complex.I * (Real.cosh ρ_q : ℂ) ^ 2‖ = Real.sinh ρ_q ^ 2 := by
  rw [hhpZ_def, hhpX_def, hhpY_def]
  exact norm_minkowski_frame_sub_center l (θ₀ / l) ρ_q hF₀ p q m

/-- Every circular helical polygon observable `chpZ` lies on the circle in $\mathbb{C}$ with
center $i\cosh^2 \rho_q$ and radius $\sinh^2 \rho_q$. -/
theorem norm_chpZ_sub_center (M : ℕ) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (q : ℕ) (m p : ℤ) :
    ‖chpZ M θ₀ ρ_q F₀ q m p - Complex.I * (Real.cosh ρ_q : ℂ) ^ 2‖ = Real.sinh ρ_q ^ 2 := by
  rw [chpZ_def, chpX_def, chpY_def]
  exact norm_minkowski_frame_sub_center (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
    hF₀ p q m

/-- Every Euclidean helical polygon observable `ehpZ` lies on the circle in $\mathbb{C}$ with
center $i\cos^2 \rho_q$ and radius $\sin^2 \rho_q$. -/
theorem norm_ehpZ_sub_center (M : ℕ) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    ‖ehpZ M θ₀ ρ_q F₀ q m p - Complex.I * (Real.cos ρ_q : ℂ) ^ 2‖ = Real.sin ρ_q ^ 2 := by
  let r : ℝ := 2 * Real.pi / (M : ℝ)
  let γ : ℝ := (M : ℝ) * θ₀ / (2 * Real.pi)
  let Δ : ℝ := evolvedActiveAngle r γ p q (m + 1) - evolvedActiveAngle r γ p q m
  have htr : ehpX M θ₀ ρ_q F₀ q m p = Real.sin ρ_q ^ 2 * Real.sin Δ := by
    rw [ehpX_def]
    simpa only [euclidEvolvedTangent_def] using
      euclidTripleProduct_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  have hdt : ehpY M θ₀ ρ_q F₀ q m p = Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 * Real.cos Δ := by
    rw [ehpY_def]
    simpa only [euclidEvolvedTangent_def] using
      euclidDot_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  rw [ehpZ_def, htr, hdt, euclid_polar ρ_q Δ, sub_sub_cancel_left, norm_neg, norm_mul,
    norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Non-degeneracy of circumference radii for Banica--Vega conserved rapidities and angles:
whenever $\rho_{0,\mathrm{hyp}} \ne 0$, $\rho_{0,\mathrm{euc}} \in (0, \pi)$, and $q \ge 2$,
both circle radii $\sinh^2(\rho_q^{\mathrm{hyp}})$ and $\sin^2(\rho_q^{\mathrm{euc}})$ are
strictly positive. -/
theorem circumference_radii_pos_of_conserved {ρ₀_hyp ρ₀_euc : ℝ} (hρ_hyp : ρ₀_hyp ≠ 0)
    (hρ_euc : ρ₀_euc ∈ Set.Ioo 0 Real.pi) {q : ℕ} (hq : 2 ≤ q) :
    0 < Real.sinh (hypConservedRapidity ρ₀_hyp q) ^ 2 ∧
      0 < Real.sin (euclidConservedAngle ρ₀_euc q) ^ 2 :=
  ⟨sq_pos_of_ne_zero (sinh_hypConservedRapidity_ne_zero hρ_hyp hq),
    sq_pos_of_ne_zero (sin_euclidConservedAngle_ne_zero hρ_euc hq)⟩

/-! ### Section 2: Euler Totient Cardinality and Corner Optimality on the Circumference -/

private lemma minkowski_circle_map_eq (ρ_q θ : ℝ) :
    Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 * Complex.exp (-(Complex.I * (θ : ℂ))) =
      Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = -(Complex.I * (θ : ℂ)) by ring]

private lemma injective_minkowski_circle_map {ρ_q : ℝ} (hρ : ρ_q ≠ 0) :
    Function.Injective (fun w : ℂ ↦
      Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 * w⁻¹) := by
  intro w₁ w₂ heq
  have hsh : Real.sinh ρ_q ≠ 0 := fun h0 ↦ hρ (Real.sinh_injective (h0.trans Real.sinh_zero.symm))
  have hc : Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hsh))
  exact inv_injective (mul_left_cancel₀ hc (add_left_cancel heq))

private lemma injective_euclid_circle_map {ρ_q : ℝ} (hρ : Real.sin ρ_q ≠ 0) :
    Function.Injective (fun w : ℂ ↦
      Complex.I * (Real.cos ρ_q : ℂ) ^ 2 - Complex.I * (Real.sin ρ_q : ℂ) ^ 2 * w) := by
  intro w₁ w₂ heq
  have hc : Complex.I * (Real.sin ρ_q : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hρ))
  exact mul_left_cancel₀ hc (by linear_combination -heq)

private lemma image_minkowski_eq_image_exp (q : ℕ) (m : ℤ) (θ₀ ρ_q : ℝ) (g : ℕ → ℂ)
    (hg : ∀ p : ℕ, Nat.Coprime ((p : ℤ)).natAbs q →
      g p = Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ)))) :
    (coprimeNumerators q).image g =
      ((coprimeNumerators q).image
        (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * Complex.I))).image
        (fun w : ℂ ↦
          Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 * w⁻¹) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun p hp ↦ ?_
  have hcop : Nat.Coprime ((p : ℤ)).natAbs q := by simpa using (mem_coprimeNumerators.mp hp).2.2
  rw [hg p hcop, minkowski_circle_map_eq]; rfl

private lemma image_euclid_eq_image_exp (q : ℕ) (m : ℤ) (θ₀ ρ_q : ℝ) (g : ℕ → ℂ)
    (hg : ∀ p : ℕ, Nat.Coprime ((p : ℤ)).natAbs q →
      g p = Complex.I * (Real.cos ρ_q : ℂ) ^ 2 -
        Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
          Complex.exp (Complex.I * (polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ))) :
    (coprimeNumerators q).image g =
      ((coprimeNumerators q).image
        (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * Complex.I))).image
        (fun w : ℂ ↦
          Complex.I * (Real.cos ρ_q : ℂ) ^ 2 - Complex.I * (Real.sin ρ_q : ℂ) ^ 2 * w) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun p hp ↦ ?_
  have hcop : Nat.Coprime ((p : ℤ)).natAbs q := by simpa using (mem_coprimeNumerators.mp hp).2.2
  rw [hg p hcop, mul_comm Complex.I (polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ)]; rfl

/-- Under `IsMaximalCornerIndex q m` with $q > 0$, $\rho_q \ne 0$, and $F_0 \in \mathrm{SO}^+(1,2)$,
`planarMinkowskiZ` attains $\varphi(q)$ distinct values over `coprimeNumerators q`. -/
theorem card_image_planarMinkowskiZ_eq_totient (l : ℝ) {ρ_q : ℝ} (hρ : ρ_q ≠ 0)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ planarMinkowskiZ l ρ_q F₀ q m p)).card =
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m 0 ρ_q _ (fun p hp ↦ by
      simpa only [polygonPhasePlanar_def] using planarMinkowskiZ_eq l ρ_q hF₀ hq m hp),
    Finset.card_image_of_injective _ (injective_minkowski_circle_map hρ),
    card_image_exp_polygonPhaseTheta_eq_totient hq hm 0]

/-- Optimality of `IsMaximalCornerIndex` for `planarMinkowskiZ` when $q > 2$. -/
theorem card_image_planarMinkowskiZ_lt_totient (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 2 < q) {m : ℤ} (hm : ¬ IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ planarMinkowskiZ l ρ_q F₀ q m p)).card <
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m 0 ρ_q _ (fun p hp ↦ by
      simpa only [polygonPhasePlanar_def] using planarMinkowskiZ_eq l ρ_q hF₀ (by omega) m hp)]
  exact Finset.card_image_le.trans_lt (card_image_exp_polygonPhaseTheta_lt_totient hq hm 0)

/-- Under `IsMaximalCornerIndex q m` with $l \ne 0$, $q > 0$, $\rho_q \ne 0$, and
$F_0 \in \mathrm{SO}^+(1,2)$, `hhpZ` attains $\varphi(q)$ distinct values over
`coprimeNumerators q`. -/
theorem card_image_hhpZ_eq_totient {l : ℝ} (hl : l ≠ 0) (θ₀ : ℝ) {ρ_q : ℝ} (hρ : ρ_q ≠ 0)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ hhpZ l θ₀ ρ_q F₀ q m p)).card =
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m θ₀ ρ_q _ (fun p hp ↦ hhpZ_eq hl θ₀ ρ_q hF₀ hq m hp),
    Finset.card_image_of_injective _ (injective_minkowski_circle_map hρ),
    card_image_exp_polygonPhaseTheta_eq_totient hq hm θ₀]

/-- Optimality of `IsMaximalCornerIndex` for `hhpZ` when $l \ne 0$ and $q > 2$. -/
theorem card_image_hhpZ_lt_totient {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 2 < q) {m : ℤ}
    (hm : ¬ IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ hhpZ l θ₀ ρ_q F₀ q m p)).card <
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m θ₀ ρ_q _
      (fun p hp ↦ hhpZ_eq hl θ₀ ρ_q hF₀ (by omega) m hp)]
  exact Finset.card_image_le.trans_lt (card_image_exp_polygonPhaseTheta_lt_totient hq hm θ₀)

/-- Under `IsMaximalCornerIndex q m` with $M > 0$, $q > 0$, $\rho_q \ne 0$, and
$F_0 \in \mathrm{SO}^+(1,2)$, `chpZ` attains $\varphi(q)$ distinct values over
`coprimeNumerators q`. -/
theorem card_image_chpZ_eq_totient {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) {ρ_q : ℝ} (hρ : ρ_q ≠ 0)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ chpZ M θ₀ ρ_q F₀ q m p)).card =
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m θ₀ ρ_q _ (fun p hp ↦ chpZ_eq hM θ₀ ρ_q hF₀ hq m hp),
    Finset.card_image_of_injective _ (injective_minkowski_circle_map hρ),
    card_image_exp_polygonPhaseTheta_eq_totient hq hm θ₀]

/-- Optimality of `IsMaximalCornerIndex` for `chpZ` when $M > 0$ and $q > 2$. -/
theorem card_image_chpZ_lt_totient {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 2 < q) {m : ℤ}
    (hm : ¬ IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ chpZ M θ₀ ρ_q F₀ q m p)).card <
      Nat.totient q := by
  rw [image_minkowski_eq_image_exp q m θ₀ ρ_q _
      (fun p hp ↦ chpZ_eq hM θ₀ ρ_q hF₀ (by omega) m hp)]
  exact Finset.card_image_le.trans_lt (card_image_exp_polygonPhaseTheta_lt_totient hq hm θ₀)

/-- Under `IsMaximalCornerIndex q m` with $M > 0$, $q > 0$, $\sin \rho_q \ne 0$, and
$F_0 \in \mathrm{SO}(3)$, `ehpZ` attains $\varphi(q)$ distinct values over `coprimeNumerators q`. -/
theorem card_image_ehpZ_eq_totient {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) {ρ_q : ℝ}
    (hρ : Real.sin ρ_q ≠ 0) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ ehpZ M θ₀ ρ_q F₀ q m p)).card =
      Nat.totient q := by
  rw [image_euclid_eq_image_exp q m θ₀ ρ_q _ (fun p hp ↦ ehpZ_eq hM θ₀ ρ_q hF₀ hq m hp),
    Finset.card_image_of_injective _ (injective_euclid_circle_map hρ),
    card_image_exp_polygonPhaseTheta_eq_totient hq hm θ₀]

/-- Optimality of `IsMaximalCornerIndex` for `ehpZ` when $M > 0$ and $q > 2$. -/
theorem card_image_ehpZ_lt_totient {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℕ} (hq : 2 < q) {m : ℤ} (hm : ¬ IsMaximalCornerIndex q m) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ ehpZ M θ₀ ρ_q F₀ q m p)).card <
      Nat.totient q := by
  rw [image_euclid_eq_image_exp q m θ₀ ρ_q _
      (fun p hp ↦ ehpZ_eq hM θ₀ ρ_q hF₀ (by omega) m hp)]
  exact Finset.card_image_le.trans_lt (card_image_exp_polygonPhaseTheta_lt_totient hq hm θ₀)

/-! ### Section 3: Canonical Observables, Three-Regime EICG, Compound CRT, and Discrepancy -/

/-- Canonical planar Minkowski circumference observable $z_q(p)$ at `canonicalCornerIndex q`. -/
noncomputable def planarMinkowskiZCanon (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (p : ℤ) : ℂ :=
  planarMinkowskiZ l ρ_q F₀ q (canonicalCornerIndex q) p

/-- Defining formula for `planarMinkowskiZCanon`. -/
theorem planarMinkowskiZCanon_def (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (p : ℤ) :
    planarMinkowskiZCanon l ρ_q F₀ q p =
      planarMinkowskiZ l ρ_q F₀ q (canonicalCornerIndex q) p := by rfl

/-- Canonical hyperbolic helical polygon circumference observable $z_q(p)$ at
`canonicalCornerIndex q`. -/
noncomputable def hhpZCanon (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (p : ℤ) : ℂ :=
  hhpZ l θ₀ ρ_q F₀ q (canonicalCornerIndex q) p

/-- Defining formula for `hhpZCanon`. -/
theorem hhpZCanon_def (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (p : ℤ) :
    hhpZCanon l θ₀ ρ_q F₀ q p = hhpZ l θ₀ ρ_q F₀ q (canonicalCornerIndex q) p := by rfl

/-- Canonical circular helical polygon circumference observable $z_q(p)$ at
`canonicalCornerIndex q`. -/
noncomputable def chpZCanon (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (p : ℤ) : ℂ :=
  chpZ M θ₀ ρ_q F₀ q (canonicalCornerIndex q) p

/-- Defining formula for `chpZCanon`. -/
theorem chpZCanon_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (p : ℤ) :
    chpZCanon M θ₀ ρ_q F₀ q p = chpZ M θ₀ ρ_q F₀ q (canonicalCornerIndex q) p := by rfl

/-- Canonical Euclidean helical polygon circumference observable $z_q(p)$ at
`canonicalCornerIndex q`. -/
noncomputable def ehpZCanon (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (p : ℤ) : ℂ :=
  ehpZ M θ₀ ρ_q F₀ q (canonicalCornerIndex q) p

/-- Defining formula for `ehpZCanon`. -/
theorem ehpZCanon_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (p : ℤ) :
    ehpZCanon M θ₀ ρ_q F₀ q p = ehpZ M θ₀ ρ_q F₀ q (canonicalCornerIndex q) p := by rfl

/-- Unconditional $\varphi(q)$-cardinality of all four canonical circumference observables for
every $q > 0$. -/
theorem card_image_canon_eq_totient {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M) (θ₀ : ℝ)
    {ρ_hyp ρ_euc : ℝ} (hρ_hyp : ρ_hyp ≠ 0) (hρ_euc : Real.sin ρ_euc ≠ 0)
    {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) :
    ((coprimeNumerators q).image (fun p : ℕ ↦ planarMinkowskiZCanon l ρ_hyp L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ hhpZCanon l θ₀ ρ_hyp L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ chpZCanon M θ₀ ρ_hyp L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ ehpZCanon M θ₀ ρ_euc R₀ q p)).card =
        Nat.totient q :=
  ⟨card_image_planarMinkowskiZ_eq_totient l hρ_hyp hL₀ hq (isMaximalCornerIndex_canonical q),
    card_image_hhpZ_eq_totient hl θ₀ hρ_hyp hL₀ hq (isMaximalCornerIndex_canonical q),
    card_image_chpZ_eq_totient hM θ₀ hρ_hyp hL₀ hq (isMaximalCornerIndex_canonical q),
    card_image_ehpZ_eq_totient hM θ₀ hρ_euc hR₀ hq (isMaximalCornerIndex_canonical q)⟩

/-- Conserved-angle/rapidity corollary of `card_image_canon_eq_totient` for $q \ge 2$:
$\rho_{\mathrm{hyp}} = \mathrm{hypConservedRapidity}(\rho_{0,\mathrm{hyp}}, q)$ and
$\rho_{\mathrm{euc}} = \mathrm{euclidConservedAngle}(\rho_{0,\mathrm{euc}}, q)$ automatically
produce non-degenerate $\varphi(q)$-point circumference orbits. -/
theorem card_image_canon_conserved_eq_totient {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M) (θ₀ : ℝ)
    {ρ₀_hyp ρ₀_euc : ℝ} (hρ_hyp : ρ₀_hyp ≠ 0) (hρ_euc : ρ₀_euc ∈ Set.Ioo 0 Real.pi)
    {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let ρh := hypConservedRapidity ρ₀_hyp q
    let ρe := euclidConservedAngle ρ₀_euc q
    ((coprimeNumerators q).image (fun p : ℕ ↦ planarMinkowskiZCanon l ρh L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ hhpZCanon l θ₀ ρh L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ chpZCanon M θ₀ ρh L₀ q p)).card =
        Nat.totient q ∧
      ((coprimeNumerators q).image (fun p : ℕ ↦ ehpZCanon M θ₀ ρe R₀ q p)).card =
        Nat.totient q :=
  card_image_canon_eq_totient hl hM θ₀ (hypConservedRapidity_ne_zero hρ_hyp hq)
    (sin_euclidConservedAngle_ne_zero hρ_euc hq) hL₀ hR₀ (by omega)

/-- First EICG circumference regime ($q$ an odd prime): for every $p \in \{1, \dots, q - 1\}$,
$u_p := \mathrm{eicgNormalized}(q, 4, 0, p) \in (0, 1)$ represents all four canonical circumference
observables with torsion phase offset $\theta_0 / q$. -/
theorem canon_eicg_odd_prime {q : ℕ} (hq : q.Prime) (hodd : Odd q) {l : ℝ} (hl : l ≠ 0)
    {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {p : ℕ} (hp : p ∈ Finset.Ico 1 q) :
    let u := eicgNormalized q 4 0 p
    u ∈ Set.Ioo (0 : ℝ) 1 ∧
      planarMinkowskiZCanon l ρ_q L₀ q p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) ∧
      hhpZCanon l θ₀ ρ_q L₀ q p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / (q : ℂ)) ∧
      chpZCanon M θ₀ ρ_q L₀ q p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / (q : ℂ)) ∧
      ehpZCanon M θ₀ ρ_q R₀ q p =
        Complex.I * (Real.cos ρ_q : ℂ) ^ 2 - Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / (q : ℂ)) := by
  intro u
  have hreg := eicg_regime_odd_prime hq hodd
  have hp_bounds := Finset.mem_Ico.mp hp
  have hcop : Nat.Coprime ((p : ℤ)).natAbs q := by
    rw [Int.natAbs_natCast, Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp_bounds.1 hp_bounds.2)
  have hcanon : canonicalCornerIndex q = 0 := by
    rw [canonicalCornerIndex_def, ite_eq_right]; obtain ⟨k, rfl⟩ := hodd; omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
  have hphase : ∀ τ : ℝ, polygonPhaseTheta q (canonicalCornerIndex q) τ p =
      2 * Real.pi * u + τ / (q : ℝ) := fun τ ↦ by
    rw [hcanon, polygonPhaseTheta_of_odd hodd, hreg.1 p]; dsimp only [u]
    rw [eicgNormalized_def]; push_cast; field_simp; ring
  refine ⟨hreg.2.2 p hp, ?_, ?_, ?_, ?_⟩
  · rw [planarMinkowskiZCanon_def, planarMinkowskiZ_eq l ρ_q hL₀ hq.pos _ hcop,
      polygonPhasePlanar_def, hphase 0, zero_div, add_zero]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [hhpZCanon_def, hhpZ_eq hl θ₀ ρ_q hL₀ hq.pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [chpZCanon_def, chpZ_eq hM θ₀ ρ_q hL₀ hq.pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [ehpZCanon_def, ehpZ_eq hM θ₀ ρ_q hR₀ hq.pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring

/-- Second EICG circumference regime ($q = 2 q'$ with $q'$ an odd prime): for every
$p \in \mathrm{coprimeNumerators}(2 q')$, $u_p := \mathrm{eicgNormalized}(q', 1, 0, p) \in (0, 1)$
represents all four canonical circumference observables with torsion phase offset
$2\theta_0 / (2 q') = \theta_0 / q'$. -/
theorem canon_eicg_two_mul_odd_prime {q' : ℕ} (hq' : q'.Prime) (hodd : Odd q') {l : ℝ}
    (hl : l ≠ 0) {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hL₀ : IsSO12 L₀) (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {p : ℕ}
    (hp : p ∈ coprimeNumerators (2 * q')) :
    let u := eicgNormalized q' 1 0 p
    u ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 * (θ₀ : ℂ) / ((2 * q' : ℕ) : ℂ) = (θ₀ : ℂ) / (q' : ℂ) ∧
      planarMinkowskiZCanon l ρ_q L₀ (2 * q') p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) ∧
      hhpZCanon l θ₀ ρ_q L₀ (2 * q') p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / (q' : ℂ)) ∧
      chpZCanon M θ₀ ρ_q L₀ (2 * q') p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / (q' : ℂ)) ∧
      ehpZCanon M θ₀ ρ_q R₀ (2 * q') p =
        Complex.I * (Real.cos ρ_q : ℂ) ^ 2 - Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / (q' : ℂ)) := by
  intro u
  have hreg := eicg_regime_two_mul_odd_prime hq' hodd
  have hmod4 : (2 * q') % 4 = 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hhalf : (2 * q') / 2 = q' := by omega
  have hq_pos : 0 < 2 * q' := by have := hq'.pos; omega
  have hcop : Nat.Coprime ((p : ℤ)).natAbs (2 * q') := by
    simpa using (mem_coprimeNumerators.mp hp).2.2
  have hcanon : canonicalCornerIndex (2 * q') = 1 := by
    rw [canonicalCornerIndex_def, ite_eq_left hmod4]
  have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'.pos.ne'
  have hq'C : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq'.pos.ne'
  have hphase : ∀ τ : ℝ, polygonPhaseTheta (2 * q') (canonicalCornerIndex (2 * q')) τ p =
      2 * Real.pi * u + τ / (q' : ℝ) := fun τ ↦ by
    rw [hcanon, polygonPhaseTheta_of_mod_four_eq_two hmod4, hhalf, hreg.1 p]; dsimp only [u]
    rw [eicgNormalized_def]; push_cast; field_simp
  refine ⟨hreg.2.2.1 p hp, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; field_simp
  · rw [planarMinkowskiZCanon_def, planarMinkowskiZ_eq l ρ_q hL₀ hq_pos _ hcop,
      polygonPhasePlanar_def, hphase 0, zero_div, add_zero]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [hhpZCanon_def, hhpZ_eq hl θ₀ ρ_q hL₀ hq_pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [chpZCanon_def, chpZ_eq hM θ₀ ρ_q hL₀ hq_pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [ehpZCanon_def, ehpZ_eq hM θ₀ ρ_q hR₀ hq_pos _ hcop, hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring

/-- Third EICG circumference regime ($q = 2^\omega$ with $\omega \ge 2$): for **every**
$p \in \mathbb{N}$ (including $p = 0$) at odd numerator $2 p - 1$,
$u_p := \mathrm{eicgNormalized}(2^\omega, 2, -1, p) \in (0, 1)$ represents all four canonical
circumference observables with torsion phase offset $2\theta_0 / 2^\omega$. -/
theorem canon_eicg_two_pow {ω : ℕ} (hω : 2 ≤ ω) {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M)
    (θ₀ ρ_q : ℝ) {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : ℕ) :
    let u := eicgNormalized (2 ^ ω) 2 (-1) p
    let p_odd : ℤ := 2 * (p : ℤ) - 1
    u ∈ Set.Ioo (0 : ℝ) 1 ∧
      planarMinkowskiZCanon l ρ_q L₀ (2 ^ ω) p_odd =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) ∧
      hhpZCanon l θ₀ ρ_q L₀ (2 ^ ω) p_odd =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) -
            2 * Complex.I * (θ₀ : ℂ) / ((2 ^ ω : ℕ) : ℂ)) ∧
      chpZCanon M θ₀ ρ_q L₀ (2 ^ ω) p_odd =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 + Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) -
            2 * Complex.I * (θ₀ : ℂ) / ((2 ^ ω : ℕ) : ℂ)) ∧
      ehpZCanon M θ₀ ρ_q R₀ (2 ^ ω) p_odd =
        Complex.I * (Real.cos ρ_q : ℂ) ^ 2 - Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) +
            2 * Complex.I * (θ₀ : ℂ) / ((2 ^ ω : ℕ) : ℂ)) := by
  intro u p_odd
  have hreg := eicg_regime_two_pow hω
  have hmod4 : (2 ^ ω) % 4 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, ω = d + 2 := ⟨ω - 2, by omega⟩
    rw [show 2 ^ (d + 2) = 4 * 2 ^ d by ring]; omega
  have hq_pos : 0 < 2 ^ ω := by positivity
  have hcanon : canonicalCornerIndex (2 ^ ω) = 0 := by
    rw [canonicalCornerIndex_def, ite_eq_right (by omega)]
  have hqR : ((2 ^ ω : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hphase : ∀ τ : ℝ, polygonPhaseTheta (2 ^ ω) (canonicalCornerIndex (2 ^ ω)) τ p_odd =
      2 * Real.pi * u + 2 * τ / ((2 ^ ω : ℕ) : ℝ) := fun τ ↦ by
    rw [hcanon, polygonPhaseTheta_of_mod_four_eq_zero hmod4, hreg.2.1 p]; dsimp only [u]
    rw [eicgNormalized_def]; push_cast; field_simp; ring
  refine ⟨hreg.2.2.1 p, ?_, ?_, ?_, ?_⟩
  · rw [planarMinkowskiZCanon_def, planarMinkowskiZ_eq l ρ_q hL₀ hq_pos _ (hreg.1 p),
      polygonPhasePlanar_def, hphase 0, mul_zero, zero_div, add_zero]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [hhpZCanon_def, hhpZ_eq hl θ₀ ρ_q hL₀ hq_pos _ (hreg.1 p), hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [chpZCanon_def, chpZ_eq hM θ₀ ρ_q hL₀ hq_pos _ (hreg.1 p), hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring
  · rw [ehpZCanon_def, ehpZ_eq hM θ₀ ρ_q hR₀ hq_pos _ (hreg.1 p), hphase θ₀]
    congr 1; congr 1; congr 1; push_cast; ring

/-- Compound EICG circumference observable on the Minkowski circle of center $i \cosh^2 \rho$ and
radius $\sinh^2 \rho$. -/
noncomputable def compoundEicgMinkowskiZ {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (ρ : ℝ)
    (p : ℕ) : ℂ :=
  Complex.I * (Real.cosh ρ : ℂ) ^ 2 +
    Complex.I * (Real.sinh ρ : ℂ) ^ 2 *
      Complex.exp (-2 * Real.pi * Complex.I * (compoundEicgNormalized q a b p : ℂ))

/-- Defining formula for `compoundEicgMinkowskiZ`. -/
theorem compoundEicgMinkowskiZ_def {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (ρ : ℝ) (p : ℕ) :
    compoundEicgMinkowskiZ q a b ρ p =
      Complex.I * (Real.cosh ρ : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (compoundEicgNormalized q a b p : ℂ)) := by rfl

/-- Compound EICG circumference observable on the Euclidean circle of center $i \cos^2 \rho$ and
radius $\sin^2 \rho$. -/
noncomputable def compoundEicgEuclidZ {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (ρ : ℝ)
    (p : ℕ) : ℂ :=
  Complex.I * (Real.cos ρ : ℂ) ^ 2 -
    Complex.I * (Real.sin ρ : ℂ) ^ 2 *
      Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a b p : ℂ))

/-- Defining formula for `compoundEicgEuclidZ`. -/
theorem compoundEicgEuclidZ_def {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (ρ : ℝ) (p : ℕ) :
    compoundEicgEuclidZ q a b ρ p =
      Complex.I * (Real.cos ρ : ℂ) ^ 2 -
        Complex.I * (Real.sin ρ : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a b p : ℂ)) := by rfl

private lemma injOn_exp_two_pi_I_Ioo :
    Set.InjOn (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) (Set.Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  dsimp only at heq
  have hmul : Complex.exp (2 * Real.pi * Complex.I * ((u₁ - u₂ : ℝ) : ℂ)) = 1 := by
    calc Complex.exp (2 * Real.pi * Complex.I * ((u₁ - u₂ : ℝ) : ℂ))
        = Complex.exp (2 * Real.pi * Complex.I * (u₁ : ℂ) -
            2 * Real.pi * Complex.I * (u₂ : ℂ)) := by push_cast; ring_nf
      _ = Complex.exp (2 * Real.pi * Complex.I * (u₁ : ℂ)) /
            Complex.exp (2 * Real.pi * Complex.I * (u₂ : ℂ)) := Complex.exp_sub _ _
      _ = 1 := by rw [heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hmul
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hk' : ((u₁ - u₂ : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    rw [hk]; ring
  have hre : u₁ - u₂ = (k : ℝ) := by exact_mod_cast congrArg Complex.re hk'
  have hlt1 : (k : ℝ) < 1 := by linarith [hu₁.2, hu₂.1]
  have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [hu₁.1, hu₂.2]
  have hk0 : k = 0 := by
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0, Int.cast_zero] at hre; linarith

/-- Every `compoundEicgMinkowskiZ` point lies on the Minkowski circle of center $i\cosh^2 \rho$
and radius $\sinh^2 \rho$, factorizes as the product of component phase factors, and attains all
$\varphi(\prod_i q_i)$ distinct values for pairwise coprime moduli $q_i > 1$ with $\rho \ne 0$. -/
theorem card_image_compoundEicgMinkowskiZ {n : ℕ} (hn : 0 < n) (q : Fin n → ℕ)
    (hq_gt1 : ∀ i, 1 < q i) (hcop : Pairwise (Nat.Coprime on q)) (a : Fin n → ℤ)
    (ha : ∀ i, Nat.Coprime (a i).natAbs (q i)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (∀ p : ℕ, ‖compoundEicgMinkowskiZ q a 0 ρ p - Complex.I * (Real.cosh ρ : ℂ) ^ 2‖ =
        Real.sinh ρ ^ 2) ∧
      (∀ p : ℕ, compoundEicgMinkowskiZ q a 0 ρ p =
        Complex.I * (Real.cosh ρ : ℂ) ^ 2 + Complex.I * (Real.sinh ρ : ℂ) ^ 2 *
          ∏ i, Complex.exp (-2 * Real.pi * Complex.I * (eicgNormalized (q i) (a i) 0 p : ℂ))) ∧
      ((coprimeNumerators (∏ i, q i)).image (compoundEicgMinkowskiZ q a 0 ρ)).card =
        Nat.totient (∏ i, q i) := by
  have hsh : Real.sinh ρ ≠ 0 := fun h0 ↦ hρ (Real.sinh_injective (h0.trans Real.sinh_zero.symm))
  have hc : Complex.I * (Real.sinh ρ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hsh))
  have hcrt := card_image_compoundEicgNormalized hn q hq_gt1 hcop a ha
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · rw [compoundEicgMinkowskiZ_def, add_sub_cancel_left]
    have harg : -2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p : ℂ) =
        ((-2 * Real.pi * compoundEicgNormalized q a 0 p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [compoundEicgMinkowskiZ_def, compoundEicgNormalized_def]
    congr 2
    simp only [Pi.zero_apply]
    set S : ℝ := ∑ i, eicgNormalized (q i) (a i) 0 p
    rw [Int.fract, ofReal_sub, ofReal_intCast]
    have harg : -2 * Real.pi * Complex.I * ((S : ℂ) - ((⌊S⌋ : ℤ) : ℂ)) =
        (-2 * Real.pi * Complex.I * (S : ℂ)) + ((⌊S⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [S, ofReal_sum, mul_sum, Complex.exp_sum]
  · have hinj : Set.InjOn (compoundEicgMinkowskiZ q a 0 ρ) (coprimeNumerators (∏ i, q i)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [compoundEicgMinkowskiZ_def, compoundEicgMinkowskiZ_def] at heq
      have hexp := mul_left_cancel₀ hc (add_left_cancel heq)
      have hexp' : Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p₁ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p₂ : ℂ)) := by
        simpa only [← Complex.exp_neg, neg_mul, neg_neg] using congrArg (·⁻¹) hexp
      have hu := injOn_exp_two_pi_I_Ioo (hcrt.1 p₁ hp₁) (hcrt.1 p₂ hp₂) hexp'
      exact hcrt.2.1 hp₁ hp₂ hu
    have hQ_pos : 0 < ∏ i, q i := Finset.prod_pos fun i _ ↦ (hq_gt1 i).pos
    rw [Finset.card_image_of_injOn hinj, card_coprimeNumerators hQ_pos]

/-- Every `compoundEicgEuclidZ` point lies on the Euclidean circle of center $i\cos^2 \rho$ and
radius $\sin^2 \rho$, factorizes as the product of component phase factors, and attains all
$\varphi(\prod_i q_i)$ distinct values for pairwise coprime moduli $q_i > 1$ with $\sin \rho \ne 0$.
-/
theorem card_image_compoundEicgEuclidZ {n : ℕ} (hn : 0 < n) (q : Fin n → ℕ)
    (hq_gt1 : ∀ i, 1 < q i) (hcop : Pairwise (Nat.Coprime on q)) (a : Fin n → ℤ)
    (ha : ∀ i, Nat.Coprime (a i).natAbs (q i)) {ρ : ℝ} (hρ : Real.sin ρ ≠ 0) :
    (∀ p : ℕ, ‖compoundEicgEuclidZ q a 0 ρ p - Complex.I * (Real.cos ρ : ℂ) ^ 2‖ =
        Real.sin ρ ^ 2) ∧
      (∀ p : ℕ, compoundEicgEuclidZ q a 0 ρ p =
        Complex.I * (Real.cos ρ : ℂ) ^ 2 - Complex.I * (Real.sin ρ : ℂ) ^ 2 *
          ∏ i, Complex.exp (2 * Real.pi * Complex.I * (eicgNormalized (q i) (a i) 0 p : ℂ))) ∧
      ((coprimeNumerators (∏ i, q i)).image (compoundEicgEuclidZ q a 0 ρ)).card =
        Nat.totient (∏ i, q i) := by
  have hc : Complex.I * (Real.sin ρ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hρ))
  have hcrt := card_image_compoundEicgNormalized hn q hq_gt1 hcop a ha
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · rw [compoundEicgEuclidZ_def, sub_sub_cancel_left, norm_neg]
    have harg : 2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p : ℂ) =
        ((2 * Real.pi * compoundEicgNormalized q a 0 p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [compoundEicgEuclidZ_def, compoundEicgNormalized_def]
    congr 2
    simp only [Pi.zero_apply]
    set S : ℝ := ∑ i, eicgNormalized (q i) (a i) 0 p
    rw [Int.fract, ofReal_sub, ofReal_intCast]
    have harg : 2 * Real.pi * Complex.I * ((S : ℂ) - ((⌊S⌋ : ℤ) : ℂ)) =
        (2 * Real.pi * Complex.I * (S : ℂ)) + ((-⌊S⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [S, ofReal_sum, mul_sum, Complex.exp_sum]
  · have hinj : Set.InjOn (compoundEicgEuclidZ q a 0 ρ) (coprimeNumerators (∏ i, q i)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [compoundEicgEuclidZ_def, compoundEicgEuclidZ_def] at heq
      have hmul :
          Complex.I * (Real.sin ρ : ℂ) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p₁ : ℂ)) =
            Complex.I * (Real.sin ρ : ℂ) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (compoundEicgNormalized q a 0 p₂ : ℂ)) :=
        sub_right_injective heq
      have hexp := mul_left_cancel₀ hc hmul
      have hu := injOn_exp_two_pi_I_Ioo (hcrt.1 p₁ hp₁) (hcrt.1 p₂ hp₂) hexp
      exact hcrt.2.1 hp₁ hp₂ hu
    have hQ_pos : 0 < ∏ i, q i := Finset.prod_pos fun i _ ↦ (hq_gt1 i).pos
    rw [Finset.card_image_of_injOn hinj, card_coprimeNumerators hQ_pos]

/-- One-dimensional point set `Fin q → Fin 1 → ℝ` formed from the full period of
`eicgNormalized q a b`, matching `NumberTheory.Discrepancy.linfStarDiscrepancy`. -/
noncomputable def eicgPointSet (q : ℕ) (a b : ℤ) : Fin q → Fin 1 → ℝ :=
  fun n _ ↦ eicgNormalized q a b n.1

/-- Defining formula for `eicgPointSet`. -/
theorem eicgPointSet_def (q : ℕ) (a b : ℤ) (n : Fin q) (i : Fin 1) :
    eicgPointSet q a b n i = eicgNormalized q a b n.1 := by rfl

/-- Every point in `eicgPointSet q a b` lies inside $[0, 1)^1$ when $q > 0$. -/
theorem eicgPointSet_mem_unitCube {q : ℕ} (hq : 0 < q) (a b : ℤ) (n : Fin q) :
    eicgPointSet q a b n ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1) :=
  fun _ _ ↦ eicgNormalized_mem_Ico hq a b n.1

/-- Pointwise local discrepancy bound for `eicgPointSet q a b` over every anchored interval
`axisBox 0 t` with $t \in [0, 1]^1$, assuming $q$ is prime and $q \nmid a$:
$|\mathrm{localDiscrepancy}(P, [0, t_0))| < 1$. -/
theorem abs_localDiscrepancy_eicgPointSet_lt_one {q : ℕ} (hq : q.Prime) {a : ℤ}
    (ha : ¬ ((q : ℤ) ∣ a)) (b : ℤ) {t : Fin 1 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    |NumberTheory.Discrepancy.localDiscrepancy (eicgPointSet q a b)
      (NumberTheory.Discrepancy.axisBox 0 t)| < 1 := by
  classical
  let P := eicgPointSet q a b
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have ht0 : t 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1 0, ht.2 0⟩
  let S : Finset ℕ := (Finset.range q).filter fun n : ℕ ↦ eicgNormalized q a b n < t 0
  have hS_coe : {n : ℕ | n < q ∧ eicgNormalized q a b n < t 0} = (S : Set ℕ) := by
    ext n; simp [S]
  have hpc : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 t) =
      S.card := by
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
    refine Finset.card_bij (fun (k : Fin q) _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        NumberTheory.Discrepancy.mem_axisBox, Fin.forall_fin_one, P, eicgPointSet_def] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk.2⟩
    · intro k₁ _ k₂ _ heq; exact Fin.ext heq
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnr, hlt⟩
      refine ⟨⟨n, Finset.mem_range.mp hnr⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        NumberTheory.Discrepancy.mem_axisBox, Fin.forall_fin_one, P, eicgPointSet_def]
      exact ⟨(eicgNormalized_mem_Ico hq.pos a b n).1, hlt⟩
  have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 t) = t 0 := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ ht.1 i), Fin.prod_univ_one]
  have hloc : NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 t) =
      (q : ℝ) * ((S.card : ℝ) / (q : ℝ) - t 0) := by
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, hpc, hvol]
    field_simp
  have hbd := abs_ncard_eicgNormalized_lt_sub_lt_inv hq ha b ht0
  rw [hS_coe, Set.ncard_coe_finset] at hbd
  rw [hloc, abs_mul, abs_of_pos hqR]
  calc (q : ℝ) * |(S.card : ℝ) / (q : ℝ) - t 0|
      < (q : ℝ) * (1 / (q : ℝ)) := mul_lt_mul_of_pos_left hbd hqR
    _ = 1 := by field_simp

/-- One-dimensional $L^\infty$ star discrepancy bound in `PaperLib.NumberTheory.Discrepancy`:
for prime $q$ with $q \nmid a$, `linfStarDiscrepancy (eicgPointSet q a b) ≤ 1`, and its
normalized star discrepancy is at most $1 / q$. -/
theorem linfStarDiscrepancy_eicgPointSet_le_one {q : ℕ} (hq : q.Prime) {a : ℤ}
    (ha : ¬ ((q : ℤ) ∣ a)) (b : ℤ) :
    NumberTheory.Discrepancy.linfStarDiscrepancy (eicgPointSet q a b) ≤ 1 := by
  rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  have hne : ((fun t ↦ |NumberTheory.Discrepancy.localDiscrepancy (eicgPointSet q a b)
      (NumberTheory.Discrepancy.axisBox 0 t)|) '' Set.Icc (0 : Fin 1 → ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro r ⟨t, ht, rfl⟩
  exact (abs_localDiscrepancy_eicgPointSet_lt_one hq ha b ht).le

/-- Normalized 1D star discrepancy bound: for prime $q$ with $q \nmid a$,
`linfStarDiscrepancy (eicgPointSet q a b) / q ≤ 1 / q`. -/
theorem linfStarDiscrepancy_eicgPointSet_div_le_inv {q : ℕ} (hq : q.Prime) {a : ℤ}
    (ha : ¬ ((q : ℤ) ∣ a)) (b : ℤ) :
    NumberTheory.Discrepancy.linfStarDiscrepancy (eicgPointSet q a b) / (q : ℝ) ≤ 1 / (q : ℝ) :=
  div_le_div_of_nonneg_right (linfStarDiscrepancy_eicgPointSet_le_one hq ha b) (Nat.cast_nonneg q)

/-! ### Section 4: Source Discrepancy Counterexamples and Joint Non-Vacuity -/

/-- The literal unedited $q \equiv 0 \pmod{4}$ phase expression $(2\pi \phi(p) m + 2\theta_0) / q$
printed in `arXiv:2311.01611v1` (lines 362 and 366), which omits the odd factor $2 m + 1$. -/
noncomputable def paperLiteralPhaseModFourZero (q : ℕ) (m : ℤ) (θ₀ : ℝ) (p : ℤ) : ℝ :=
  (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + 2 * θ₀) / (q : ℝ)

/-- Defining formula for `paperLiteralPhaseModFourZero`. -/
theorem paperLiteralPhaseModFourZero_def (q : ℕ) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    paperLiteralPhaseModFourZero q m θ₀ p =
      (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + 2 * θ₀) / (q : ℝ) := by rfl

private lemma sinh_one_ne_zero : Real.sinh 1 ≠ 0 :=
  fun h0 ↦ one_ne_zero (Real.sinh_injective (h0.trans Real.sinh_zero.symm))

private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

/-- Genuine polygonal counterexample at $q = 4, p = 1, m = 0, \theta_0 = 0$ witnessing that on the
actual evolved polygon, `planarMinkowskiX` equals $\sinh^2(1) \ne 0$ and `ehpX` equals
$\sin^2(1) \ne 0$ whereas `paperLiteralPhaseModFourZero 4 0 0 1 = 0`, and that `planarMinkowskiZ`
attains $\varphi(4) = 2$ distinct values at $m = 0$ whereas the literal formula collapses to $1$. -/
theorem erratum_mainresult_mod_four_zero_counterexample :
    planarMinkowskiX 1 1 1 4 0 1 = Real.sinh 1 ^ 2 ∧
      planarMinkowskiX 1 1 1 4 0 1 ≠
        Real.sinh 1 ^ 2 * Real.sin (paperLiteralPhaseModFourZero 4 0 0 1) ∧
      ehpX 3 0 1 1 4 0 1 = Real.sin 1 ^ 2 ∧
      ehpX 3 0 1 1 4 0 1 ≠ Real.sin 1 ^ 2 * Real.sin (paperLiteralPhaseModFourZero 4 0 0 1) ∧
      ((coprimeNumerators 4).image (fun p : ℕ ↦ planarMinkowskiZ 1 1 1 4 0 p)).card = 2 ∧
      ((coprimeNumerators 4).image (fun p : ℕ ↦
        Complex.I * (Real.cosh 1 : ℂ) ^ 2 + Complex.I * (Real.sinh 1 : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (paperLiteralPhaseModFourZero 4 0 0 p : ℂ))))).card = 1 := by
  have hphi : modularPhi 4 1 = 1 :=
    modularPhi_eq_of_mod_four_eq_zero_mul_eq_one rfl (by decide) (by decide)
  have hph : polygonPhaseTheta 4 0 0 1 = Real.pi / 2 := by
    rw [polygonPhaseTheta_of_mod_four_eq_zero (by decide), hphi]; push_cast; ring
  have hlit0 : ∀ p : ℤ, paperLiteralPhaseModFourZero 4 0 0 p = 0 := fun p ↦ by
    simp [paperLiteralPhaseModFourZero_def]
  have hx_hyp : planarMinkowskiX 1 1 1 4 0 1 = Real.sinh 1 ^ 2 := by
    rw [planarMinkowskiX_eq 1 1 isSO12_one (by decide) 0 (by decide), polygonPhasePlanar_def, hph,
      Real.sin_pi_div_two, mul_one]
  have hx_euc : ehpX 3 0 1 1 4 0 1 = Real.sin 1 ^ 2 := by
    rw [ehpX_eq (by decide) 0 1 (one_mem _) (by decide) 0 (by decide), hph, Real.sin_pi_div_two,
      mul_one]
  have hsh_pos : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero sinh_one_ne_zero
  have hsn_pos : 0 < Real.sin 1 ^ 2 := sq_pos_of_pos sin_one_pos
  refine ⟨hx_hyp, ?_, hx_euc, ?_, ?_, ?_⟩
  · rw [hx_hyp, hlit0 1, Real.sin_zero, mul_zero]; exact hsh_pos.ne'
  · rw [hx_euc, hlit0 1, Real.sin_zero, mul_zero]; exact hsn_pos.ne'
  · have hm : IsMaximalCornerIndex 4 0 := by rw [isMaximalCornerIndex_def]; decide
    rw [card_image_planarMinkowskiZ_eq_totient 1 one_ne_zero isSO12_one (by decide) hm]; decide
  · have hne : (coprimeNumerators 4).Nonempty := ⟨1, mem_coprimeNumerators.mpr (by decide)⟩
    simp only [hlit0, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [Finset.image_const hne, Finset.card_singleton]

/-- Concrete $q = 3$ ($3 \equiv 3 \pmod{4} \ne 1$) evaluation witnessing that odd denominators
$q \equiv 3 \pmod{4}$ satisfy the odd-$q$ polygonal phase formula identically. -/
theorem erratum_odd_mod_four_three_witness :
    3 % 4 = 3 ∧ 3 % 4 ≠ 1 ∧ 3 % 2 = 1 ∧
      planarMinkowskiZ 1 1 1 3 0 1 =
        Complex.I * (Real.cosh 1 : ℂ) ^ 2 + Complex.I * (Real.sinh 1 : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) ∧
      ehpZ 3 (Real.pi / 3) 1 1 3 0 1 =
        Complex.I * (Real.cos 1 : ℂ) ^ 2 - Complex.I * (Real.sin 1 : ℂ) ^ 2 *
          Complex.exp (Complex.I * ((7 * Real.pi / 9 : ℝ) : ℂ)) := by
  have hphi : modularPhi 3 1 = 1 :=
    modularPhi_eq_of_odd_mul_eq_one ⟨1, by ring⟩ (by decide) (by decide)
  have h0 : polygonPhasePlanar 3 0 1 = 2 * Real.pi / 3 := by
    rw [polygonPhasePlanar_def, polygonPhaseTheta_of_odd ⟨1, by ring⟩, hphi]; push_cast; ring
  have hθ : polygonPhaseTheta 3 0 (Real.pi / 3) 1 = 7 * Real.pi / 9 := by
    rw [polygonPhaseTheta_of_odd ⟨1, by ring⟩, hphi]; push_cast; ring
  refine ⟨rfl, by decide, rfl, ?_, ?_⟩
  · rw [planarMinkowskiZ_eq 1 1 isSO12_one (by decide) 0 (by decide), h0]
  · rw [ehpZ_eq (by decide) (Real.pi / 3) 1 (one_mem _) (by decide) 0 (by decide), hθ]

/-- Genuine polygonal counterexample at $q = 6 = 2 \cdot 3$, $p = 1$, $\theta_0 = \pi / 2$
witnessing that for even $q$, the canonical helical circumference torsion offset is
$2\theta_0 / q = \theta_0 / 3$, which strictly differs from the $\theta_0 / q = \theta_0 / 6$
offset printed in Section 3 (lines 396--398). -/
theorem erratum_even_torsion_offset_counterexample :
    let θ₀ : ℝ := Real.pi / 2
    let u : ℝ := eicgNormalized 3 1 0 1
    hhpZCanon 1 θ₀ 1 1 6 1 ≠
        Complex.I * (Real.cosh 1 : ℂ) ^ 2 + Complex.I * (Real.sinh 1 : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 6) ∧
      ehpZCanon 3 θ₀ 1 1 6 1 ≠
        Complex.I * (Real.cos 1 : ℂ) ^ 2 - Complex.I * (Real.sin 1 : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 6) := by
  intro θ₀ u
  have hreg := canon_eicg_two_mul_odd_prime (q' := 3) (by decide) ⟨1, by ring⟩ one_ne_zero
    (by decide : 0 < 3) θ₀ 1 isSO12_one (one_mem _) (p := 1) (mem_coprimeNumerators.mpr (by decide))
  have hsin12 : Real.sin (Real.pi / 12) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  constructor
  · intro heq
    have htrue : hhpZCanon 1 θ₀ 1 1 6 1 =
        Complex.I * (Real.cosh 1 : ℂ) ^ 2 + Complex.I * (Real.sinh 1 : ℂ) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 3) := by
      simpa [u] using hreg.2.2.2.1
    rw [htrue] at heq
    have hc : Complex.I * (Real.sinh 1 : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr sinh_one_ne_zero))
    have hexp_eq := mul_left_cancel₀ hc (add_left_cancel heq)
    have hmul := congrArg (· * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) +
      Complex.I * (θ₀ : ℂ) / 3)) hexp_eq
    rw [← Complex.exp_add, ← Complex.exp_add] at hmul
    have h1 : -2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 3 +
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 3) = 0 := by ring
    have h2 : -2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 6 +
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 3) =
        ((Real.pi / 12 : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ₀]; push_cast; ring
    rw [h1, h2, Complex.exp_zero] at hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.one_im, Complex.exp_ofReal_mul_I_im] at him
    exact hsin12 him.symm
  · intro heq
    have htrue : ehpZCanon 3 θ₀ 1 1 6 1 =
        Complex.I * (Real.cos 1 : ℂ) ^ 2 - Complex.I * (Real.sin 1 : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 3) := by
      simpa [u] using hreg.2.2.2.2.2
    rw [htrue] at heq
    have hc : Complex.I * (Real.sin 1 : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr sin_one_pos.ne'))
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 3) =
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 6) :=
      mul_left_cancel₀ hc (by linear_combination -heq)
    have hmul := congrArg (· * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) -
      Complex.I * (θ₀ : ℂ) / 6)) hexp_eq
    rw [← Complex.exp_add, ← Complex.exp_add] at hmul
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 3 +
        (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 6) =
        ((Real.pi / 12 : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ₀]; push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) + Complex.I * (θ₀ : ℂ) / 6 +
        (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) - Complex.I * (θ₀ : ℂ) / 6) = 0 := by ring
    rw [h1, h2, Complex.exp_zero] at hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.one_im, Complex.exp_ofReal_mul_I_im] at him
    exact hsin12 him

/-- Joint intended-domain non-vacuity witness across non-identity frames
$L_0 \in \mathrm{SO}^+(1,2) \setminus \{I\}$ and $R_0 \in \mathrm{SO}(3) \setminus \{I\}$, nonzero
torsion $\theta_0 = \pi / 3$, positive conserved circle radii across all four residue classes of
$q \bmod 4$ ($q \in \{5, 3, 6, 8\}$), global continuity of all four evolved polygonal curves, exact
$\varphi(q)$ circumference cardinalities, and the $1 / 5$ normalized star discrepancy bound for the
prime EICG point set at $q = 5$. -/
theorem joint_nonvacuity_polygonal_pseudorandomness :
    let L₀ := hypCornerMatrix (1 / 2) (1 / 3)
    let R₀ := euclidCornerMatrix (1 / 2) (1 / 3)
    let θ₀ := Real.pi / 3
    let ρe₀ := Real.pi / 2
    IsSO12 L₀ ∧ L₀ ≠ 1 ∧ R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ R₀ ≠ 1 ∧
      (∀ q ∈ ({5, 3, 6, 8} : Finset ℕ),
        0 < Real.sinh (hypConservedRapidity 1 q) ^ 2 ∧
          0 < Real.sin (euclidConservedAngle ρe₀ q) ^ 2 ∧
          Continuous (minkowskiEvolvedCurve 0 1 0 (hypConservedRapidity 1 q) L₀ 1 q) ∧
          Continuous (minkowskiEvolvedCurve 0 1 θ₀ (hypConservedRapidity 1 q) L₀ 1 q) ∧
          Continuous
            (minkowskiEvolvedCurve 0 (2 * Real.pi / 3) (3 * θ₀ / (2 * Real.pi))
              (hypConservedRapidity 1 q) L₀ 1 q) ∧
          Continuous
            (euclidEvolvedCurve 0 (2 * Real.pi / 3) (3 * θ₀ / (2 * Real.pi))
              (euclidConservedAngle ρe₀ q) R₀ 1 q)) ∧
      ((coprimeNumerators 5).image
        (fun p : ℕ ↦ hhpZCanon 1 θ₀ (hypConservedRapidity 1 5) L₀ 5 p)).card = 4 ∧
      ((coprimeNumerators 5).image
        (fun p : ℕ ↦ ehpZCanon 3 θ₀ (euclidConservedAngle ρe₀ 5) R₀ 5 p)).card = 4 ∧
      ((coprimeNumerators 3).image
        (fun p : ℕ ↦ hhpZCanon 1 θ₀ (hypConservedRapidity 1 3) L₀ 3 p)).card = 2 ∧
      ((coprimeNumerators 3).image
        (fun p : ℕ ↦ ehpZCanon 3 θ₀ (euclidConservedAngle ρe₀ 3) R₀ 3 p)).card = 2 ∧
      ((coprimeNumerators 6).image
        (fun p : ℕ ↦ hhpZCanon 1 θ₀ (hypConservedRapidity 1 6) L₀ 6 p)).card = 2 ∧
      ((coprimeNumerators 6).image
        (fun p : ℕ ↦ ehpZCanon 3 θ₀ (euclidConservedAngle ρe₀ 6) R₀ 6 p)).card = 2 ∧
      ((coprimeNumerators 8).image
        (fun p : ℕ ↦ hhpZCanon 1 θ₀ (hypConservedRapidity 1 8) L₀ 8 p)).card = 4 ∧
      ((coprimeNumerators 8).image
        (fun p : ℕ ↦ ehpZCanon 3 θ₀ (euclidConservedAngle ρe₀ 8) R₀ 8 p)).card = 4 ∧
      NumberTheory.Discrepancy.linfStarDiscrepancy (eicgPointSet 5 4 0) / (5 : ℝ) ≤ 1 / 5 := by
  intro L₀ R₀ θ₀ ρe₀
  have hL₀ : IsSO12 L₀ := isSO12_hypCornerMatrix (1 / 2) (1 / 3)
  have hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    euclidCornerMatrix_mem_specialOrthogonalGroup (1 / 2) (1 / 3)
  have hL_ne : L₀ ≠ 1 := by
    intro heq
    have h00 : L₀ 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := congrFun (congrFun heq 0) 0
    simp only [L₀, hypCornerMatrix_apply_zero_zero, Matrix.one_apply_eq] at h00
    exact (Real.one_lt_cosh.mpr (by norm_num : (1 / 2 : ℝ) ≠ 0)).ne' h00
  have hR_ne : R₀ ≠ 1 := by
    intro heq
    have h00 : R₀ 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := congrFun (congrFun heq 0) 0
    simp only [R₀, euclidCornerMatrix_apply_zero_zero, Matrix.one_apply_eq] at h00
    have hlt : Real.cos (1 / 2) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨by norm_num, by linarith [Real.pi_gt_three]⟩) (by norm_num)
    rw [Real.cos_zero] at hlt
    exact hlt.ne h00
  have hρe₀ : ρe₀ ∈ Set.Ioo 0 Real.pi := by
    dsimp only [ρe₀]
    exact ⟨div_pos Real.pi_pos zero_lt_two, div_lt_self Real.pi_pos one_lt_two⟩
  have hr_pos : 0 < 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hq_all : ∀ q : ℕ, 2 ≤ q →
      0 < Real.sinh (hypConservedRapidity 1 q) ^ 2 ∧
        0 < Real.sin (euclidConservedAngle ρe₀ q) ^ 2 ∧
        Continuous (minkowskiEvolvedCurve 0 1 0 (hypConservedRapidity 1 q) L₀ 1 q) ∧
        Continuous (minkowskiEvolvedCurve 0 1 θ₀ (hypConservedRapidity 1 q) L₀ 1 q) ∧
        Continuous
          (minkowskiEvolvedCurve 0 (2 * Real.pi / 3) (3 * θ₀ / (2 * Real.pi))
            (hypConservedRapidity 1 q) L₀ 1 q) ∧
        Continuous
          (euclidEvolvedCurve 0 (2 * Real.pi / 3) (3 * θ₀ / (2 * Real.pi))
            (euclidConservedAngle ρe₀ q) R₀ 1 q) := fun q hq ↦
    ⟨(circumference_radii_pos_of_conserved one_ne_zero hρe₀ hq).1,
      (circumference_radii_pos_of_conserved one_ne_zero hρe₀ hq).2,
      continuous_minkowskiEvolvedCurve 0 one_pos 0 _ L₀ 1 (by omega),
      continuous_minkowskiEvolvedCurve 0 one_pos θ₀ _ L₀ 1 (by omega),
      continuous_minkowskiEvolvedCurve 0 hr_pos _ _ L₀ 1 (by omega),
      continuous_euclidEvolvedCurve 0 hr_pos _ _ R₀ 1 (by omega)⟩
  have hcard := fun (q : ℕ) (hq : 2 ≤ q) ↦
    card_image_canon_conserved_eq_totient one_ne_zero (by decide : 0 < 3) θ₀
      one_ne_zero hρe₀ hL₀ hR₀ hq
  refine ⟨hL₀, hL_ne, hR₀, hR_ne, fun q hq ↦ hq_all q (by fin_cases hq <;> decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hcard 5 (by decide)).2.1
  · exact (hcard 5 (by decide)).2.2.2
  · exact (hcard 3 (by decide)).2.1
  · exact (hcard 3 (by decide)).2.2.2
  · exact (hcard 6 (by decide)).2.1
  · exact (hcard 6 (by decide)).2.2.2
  · exact (hcard 8 (by decide)).2.1
  · exact (hcard 8 (by decide)).2.2.2
  · have h5 :=
      linfStarDiscrepancy_eicgPointSet_div_le_inv (q := 5) (a := 4) (by decide) (by decide) 0
    norm_num at h5; exact h5

end Papers.arxiv_2311_01611
