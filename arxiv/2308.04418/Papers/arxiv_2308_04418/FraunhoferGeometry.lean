module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Petrov, Josep Miquel Jornet, Arjun
   Singh, "Near-field 6G Networks: Why Mobile Terahertz Communications MUST Operate in the Near
   Field", arXiv:2308.04418 (v1), https://arxiv.org/abs/2308.04418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04418.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Fraunhofer Distance Geometry for Two Square Antenna Arrays

This module formalizes the geometric ray-length derivation of the two-array Fraunhofer far-field
distance between two aligned broadside square antenna arrays in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Papers.arxiv_2308_04418.rayLengths`: set of Euclidean distances between points on the
  transmit array `txArray D₁` and the receive array `rxArray D₂ d`.
- `Papers.arxiv_2308_04418.longestRay`: opposite-corner diagonal distance
  $\sqrt{d^2 + z^2}$ with $z = (D_1^{(r)} + D_2^{(r)}) / 2 = (D_1 + D_2) / \sqrt{2}$.
- `Papers.arxiv_2308_04418.phaseDiscrepancy`: maximum phase discrepancy
  $(2 \pi / \lambda)(d_{\mathrm{L}} - d)$ across all point-to-point rays.
- `Papers.arxiv_2308_04418.sInf_rayLengths_eq`,
  `Papers.arxiv_2308_04418.sSup_rayLengths_eq`: exact extremal ray lengths $d_{\mathrm{S}} = d$
  and $d_{\mathrm{L}} = \sqrt{d^2 + z^2}$.
- `Papers.arxiv_2308_04418.fraunhofer_exact_quadratic_iff`,
  `Papers.arxiv_2308_04418.fraunhofer_exact_threshold_iff`,
  `Papers.arxiv_2308_04418.fraunhofer_approx_excess`,
  `Papers.arxiv_2308_04418.fraunhofer_approx_sufficient`,
  `Papers.arxiv_2308_04418.twoArrayFraunhoferDist_single_eq`: exact $\pi/8$ phase-discrepancy
  threshold, conservative high-frequency approximation $4(D_1 + D_2)^2 / \lambda$, and reduction to
  the single-aperture Fraunhofer distance.

## Source correspondence

- `mobile_near_field_theory_43_arxiv.tex` (`arXiv:2308.04418v1`):
  - Appendix `\ref{app:fraunhofer_distance_array}` and Figure `\ref{fig:app_a_1}`
    (`pic/NF_Appendix_A_03.pdf`): extremal rays $d_{\mathrm{S}}$, $d_{\mathrm{L}}$, transverse
    offset $z = (D_1^{(r)} + D_2^{(r)})/2$.
  - Equations `\eqref{eq:app_a_d_f}`, `\eqref{eq:app_a_1}`, `\eqref{eq:app_a_2}`,
    `\eqref{eq:app_a_3}`, `\eqref{eq:app_a_4}`, and `\eqref{eq:d_f_arrays}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04418

/-! ### Ray Lengths, Extremal Paths, and Phase Discrepancy -/

/-- Set of Euclidean distances `dist p q` between points `p ∈ txArray D₁` and
`q ∈ rxArray D₂ d`. -/
@[expose] def rayLengths (D₁ D₂ d : ℝ) : Set ℝ :=
  {r | ∃ p ∈ txArray D₁, ∃ q ∈ rxArray D₂ d, r = dist p q}

/-- Definitional unfolding of `rayLengths`. -/
theorem rayLengths_def (D₁ D₂ d : ℝ) :
    rayLengths D₁ D₂ d = {r | ∃ p ∈ txArray D₁, ∃ q ∈ rxArray D₂ d, r = dist p q} :=
  rfl

/-- Membership characterization for `rayLengths`. -/
@[simp]
theorem mem_rayLengths_iff {D₁ D₂ d r : ℝ} :
    r ∈ rayLengths D₁ D₂ d ↔ ∃ p ∈ txArray D₁, ∃ q ∈ rxArray D₂ d, r = dist p q :=
  Iff.rfl

/-- Maximum corner-to-corner propagation path length
$d_{\mathrm{L}} = \sqrt{d^2 + ((D_1 + D_2)/\sqrt{2})^2}$. -/
@[expose] noncomputable def longestRay (D₁ D₂ d : ℝ) : ℝ :=
  Real.sqrt (d ^ 2 + transverseHalfSum D₁ D₂ ^ 2)

/-- Definitional unfolding of `longestRay`. -/
theorem longestRay_def (D₁ D₂ d : ℝ) :
    longestRay D₁ D₂ d = Real.sqrt (d ^ 2 + transverseHalfSum D₁ D₂ ^ 2) :=
  rfl

/-- Expression for `longestRay` in terms of the array diagonals
`arrayDiagonal D₁` and `arrayDiagonal D₂`. -/
theorem longestRay_eq_arrayDiagonal (D₁ D₂ d : ℝ) :
    longestRay D₁ D₂ d = Real.sqrt (d ^ 2 + ((arrayDiagonal D₁ + arrayDiagonal D₂) / 2) ^ 2) := by
  rw [longestRay_def, arrayDiagonal_add_div_two]

/-- Closed-form expression `longestRay D₁ D₂ d = Real.sqrt (d ^ 2 + (D₁ + D₂) ^ 2 / 2)`. -/
theorem longestRay_eq_sqrt (D₁ D₂ d : ℝ) :
    longestRay D₁ D₂ d = Real.sqrt (d ^ 2 + (D₁ + D₂) ^ 2 / 2) := by
  rw [longestRay_def, transverseHalfSum_sq]

/-- Maximum carrier phase discrepancy $(2 \pi / \lambda)(d_{\mathrm{L}} - d)$ across the
coaxial square antenna arrays at separation `d` and wavelength `lam`. -/
@[expose] noncomputable def phaseDiscrepancy (D₁ D₂ d lam : ℝ) : ℝ :=
  (2 * Real.pi / lam) * (longestRay D₁ D₂ d - d)

/-- Definitional unfolding of `phaseDiscrepancy`. -/
theorem phaseDiscrepancy_def (D₁ D₂ d lam : ℝ) :
    phaseDiscrepancy D₁ D₂ d lam = (2 * Real.pi / lam) * (longestRay D₁ D₂ d - d) :=
  rfl

private theorem dist_sq_coords (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq]

private theorem dist_coords (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq]

/-! ### Shortest and Longest Propagation Paths -/

/-- Every ray between `txArray D₁` and `rxArray D₂ d` has length at least `d` when `0 ≤ d`. -/
theorem dist_ge_of_mem_tx_rx {D₁ D₂ d : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}
    (hd : 0 ≤ d) (hp : p ∈ txArray D₁) (hq : q ∈ rxArray D₂ d) : d ≤ dist p q := by
  have hp2 : p 2 = 0 := (mem_txArray_iff.mp hp).2.2
  have hq2 : q 2 = d := (mem_rxArray_iff.mp hq).2.2
  have hsq : d ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_coords, hp2, hq2]
    have h0 : 0 ≤ (p 0 - q 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (p 1 - q 1) ^ 2 := sq_nonneg _
    nlinarith
  calc
    d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ dist p q := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt hsq

/-- The center-to-center ray between `(0, 0, 0) ∈ txArray D₁` and `(0, 0, d) ∈ rxArray D₂ d`
attains distance `d` whenever `0 ≤ D₁`, `0 ≤ D₂`, and `0 ≤ d`. -/
theorem exists_mem_tx_rx_dist_eq {D₁ D₂ d : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : 0 ≤ d) :
    ∃ p ∈ txArray D₁, ∃ q ∈ rxArray D₂ d, dist p q = d := by
  refine ⟨WithLp.toLp 2 ![0, 0, 0], ?_, WithLp.toLp 2 ![0, 0, d], ?_, ?_⟩
  · rw [mem_txArray_iff]
    refine ⟨?_, ?_, rfl⟩ <;> simp [abs_zero] <;> linarith
  · rw [mem_rxArray_iff]
    refine ⟨?_, ?_, rfl⟩ <;> simp [abs_zero] <;> linarith
  · rw [dist_coords]
    have hrad : (WithLp.toLp 2 ![0, 0, (0 : ℝ)] 0 - WithLp.toLp 2 ![0, 0, d] 0) ^ 2 +
        (WithLp.toLp 2 ![0, 0, (0 : ℝ)] 1 - WithLp.toLp 2 ![0, 0, d] 1) ^ 2 +
        (WithLp.toLp 2 ![0, 0, (0 : ℝ)] 2 - WithLp.toLp 2 ![0, 0, d] 2) ^ 2 = d ^ 2 := by
      simp
    rw [hrad, Real.sqrt_sq hd]

/-- The shortest ray length between `txArray D₁` and `rxArray D₂ d` equals `d`. -/
theorem sInf_rayLengths_eq {D₁ D₂ d : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : 0 ≤ d) :
    sInf (rayLengths D₁ D₂ d) = d := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_mem_tx_rx_dist_eq hD₁ hD₂ hd
  have hmem : d ∈ rayLengths D₁ D₂ d := mem_rayLengths_iff.mpr ⟨p, hp, q, hq, hpq.symm⟩
  have hbdd : BddBelow (rayLengths D₁ D₂ d) := by
    refine ⟨d, fun r hr ↦ ?_⟩
    obtain ⟨p', hp', q', hq', rfl⟩ := mem_rayLengths_iff.mp hr
    exact dist_ge_of_mem_tx_rx hd hp' hq'
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨d, hmem⟩ fun r hr ↦ ?_)
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_rayLengths_iff.mp hr
  exact dist_ge_of_mem_tx_rx hd hp' hq'

/-- Every ray between `txArray D₁` and `rxArray D₂ d` has length at most `longestRay D₁ D₂ d`. -/
theorem dist_le_longestRay_of_mem_tx_rx {D₁ D₂ d : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ txArray D₁) (hq : q ∈ rxArray D₂ d) :
    dist p q ≤ longestRay D₁ D₂ d := by
  have hp' := mem_txArray_iff.mp hp
  have hq' := mem_rxArray_iff.mp hq
  have hdiff0 : |p 0 - q 0| ≤ (D₁ + D₂) / 2 := by
    calc
      |p 0 - q 0| ≤ |p 0| + |q 0| := abs_sub _ _
      _ ≤ D₁ / 2 + D₂ / 2 := add_le_add hp'.1 hq'.1
      _ = (D₁ + D₂) / 2 := by ring
  have hdiff1 : |p 1 - q 1| ≤ (D₁ + D₂) / 2 := by
    calc
      |p 1 - q 1| ≤ |p 1| + |q 1| := abs_sub _ _
      _ ≤ D₁ / 2 + D₂ / 2 := add_le_add hp'.2.1 hq'.2.1
      _ = (D₁ + D₂) / 2 := by ring
  have hsq0 : (p 0 - q 0) ^ 2 ≤ ((D₁ + D₂) / 2) ^ 2 := by
    rw [← sq_abs (p 0 - q 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff0 2
  have hsq1 : (p 1 - q 1) ^ 2 ≤ ((D₁ + D₂) / 2) ^ 2 := by
    rw [← sq_abs (p 1 - q 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff1 2
  have hsq : dist p q ^ 2 ≤ d ^ 2 + transverseHalfSum D₁ D₂ ^ 2 := by
    rw [dist_sq_coords, hp'.2.2, hq'.2.2, transverseHalfSum_sq]
    linarith
  rw [longestRay_def]
  exact Real.le_sqrt_of_sq_le hsq

/-- Opposite corners `(D₁/2, D₁/2, 0) ∈ txArray D₁` and `(-D₂/2, -D₂/2, d) ∈ rxArray D₂ d`
attain the maximum ray length `longestRay D₁ D₂ d` whenever `0 ≤ D₁` and `0 ≤ D₂`. -/
theorem exists_mem_tx_rx_dist_eq_longestRay {D₁ D₂ d : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    ∃ p ∈ txArray D₁, ∃ q ∈ rxArray D₂ d, dist p q = longestRay D₁ D₂ d := by
  refine ⟨WithLp.toLp 2 ![D₁ / 2, D₁ / 2, 0], ?_,
    WithLp.toLp 2 ![-D₂ / 2, -D₂ / 2, d], ?_, ?_⟩
  · rw [mem_txArray_iff]
    refine ⟨?_, ?_, rfl⟩ <;> simp [abs_of_nonneg (by linarith : 0 ≤ D₁ / 2)]
  · rw [mem_rxArray_iff]
    refine ⟨?_, ?_, rfl⟩ <;> simp [neg_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ D₂ / 2)]
  · rw [dist_coords, longestRay_eq_sqrt]
    congr 1
    simp
    ring

/-- The longest ray length between `txArray D₁` and `rxArray D₂ d` equals
`longestRay D₁ D₂ d`. -/
theorem sSup_rayLengths_eq {D₁ D₂ d : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    sSup (rayLengths D₁ D₂ d) = longestRay D₁ D₂ d := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_mem_tx_rx_dist_eq_longestRay (d := d) hD₁ hD₂
  have hmem : longestRay D₁ D₂ d ∈ rayLengths D₁ D₂ d :=
    mem_rayLengths_iff.mpr ⟨p, hp, q, hq, hpq.symm⟩
  have hbdd : BddAbove (rayLengths D₁ D₂ d) := by
    refine ⟨longestRay D₁ D₂ d, fun r hr ↦ ?_⟩
    obtain ⟨p', hp', q', hq', rfl⟩ := mem_rayLengths_iff.mp hr
    exact dist_le_longestRay_of_mem_tx_rx hp' hq'
  refine le_antisymm (csSup_le ⟨longestRay D₁ D₂ d, hmem⟩ fun r hr ↦ ?_) (le_csSup hbdd hmem)
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_rayLengths_iff.mp hr
  exact dist_le_longestRay_of_mem_tx_rx hp' hq'

/-! ### Phase Discrepancy and Exact vs. Approximate Fraunhofer Thresholds -/

/-- The $\pi/8$ phase-discrepancy condition is equivalent to a path-length difference of at most
$\lambda / 16$. -/
theorem phaseDiscrepancy_le_pi_div_eight_iff_path_diff {D₁ D₂ d lam : ℝ} (hlam : 0 < lam) :
    phaseDiscrepancy D₁ D₂ d lam ≤ Real.pi / 8 ↔ longestRay D₁ D₂ d - d ≤ lam / 16 := by
  rw [phaseDiscrepancy_def]
  have hcoeff : 0 < 2 * Real.pi / lam := div_pos (mul_pos two_pos Real.pi_pos) hlam
  have hid : (2 * Real.pi / lam) * (lam / 16) = Real.pi / 8 := by field_simp; norm_num
  constructor
  · intro h
    have hmul : (2 * Real.pi / lam) * (longestRay D₁ D₂ d - d) ≤
        (2 * Real.pi / lam) * (lam / 16) := by linarith
    exact le_of_mul_le_mul_left hmul hcoeff
  · intro h
    have hmul : (2 * Real.pi / lam) * (longestRay D₁ D₂ d - d) ≤
        (2 * Real.pi / lam) * (lam / 16) :=
      mul_le_mul_of_nonneg_left h hcoeff.le
    linarith

/-- Quadratic equivalence for the $\lambda/16$ path-difference bound in terms of the array
diagonals `arrayDiagonal D₁` and `arrayDiagonal D₂`. -/
theorem fraunhofer_exact_quadratic_iff {D₁ D₂ d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) :
    longestRay D₁ D₂ d - d ≤ lam / 16 ↔
      (arrayDiagonal D₁ + arrayDiagonal D₂) ^ 2 / 4 ≤ d * lam / 8 + lam ^ 2 / 256 := by
  rw [longestRay_eq_arrayDiagonal, sub_le_iff_le_add',
    Real.sqrt_le_iff]
  have hnonneg : 0 ≤ d + lam / 16 := by linarith
  have hdiag : ((arrayDiagonal D₁ + arrayDiagonal D₂) / 2) ^ 2 =
      (arrayDiagonal D₁ + arrayDiagonal D₂) ^ 2 / 4 := by ring
  have hsq : (d + lam / 16) ^ 2 = d ^ 2 + (d * lam / 8 + lam ^ 2 / 256) := by ring
  constructor
  · rintro ⟨_, h⟩
    linarith [h, hdiag, hsq]
  · intro h
    exact ⟨hnonneg, by linarith [h, hdiag, hsq]⟩

/-- Exact separation threshold characterizing `phaseDiscrepancy D₁ D₂ d lam ≤ Real.pi / 8` via
`exactTwoArrayFraunhoferDist D₁ D₂ lam ≤ d`. -/
theorem fraunhofer_exact_threshold_iff {D₁ D₂ d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) :
    phaseDiscrepancy D₁ D₂ d lam ≤ Real.pi / 8 ↔
      exactTwoArrayFraunhoferDist D₁ D₂ lam ≤ d := by
  rw [phaseDiscrepancy_le_pi_div_eight_iff_path_diff hlam,
    fraunhofer_exact_quadratic_iff hd hlam, exactTwoArrayFraunhoferDist_def]
  have hdiag : (arrayDiagonal D₁ + arrayDiagonal D₂) ^ 2 / 4 = (D₁ + D₂) ^ 2 / 2 := by
    have hsq : ((arrayDiagonal D₁ + arrayDiagonal D₂) / 2) ^ 2 = (D₁ + D₂) ^ 2 / 2 := by
      rw [arrayDiagonal_add_div_two, transverseHalfSum_sq]
    linarith
  rw [hdiag]
  have hlam8 : 0 < lam / 8 := by linarith
  constructor
  · intro h
    have hmul : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) ≤ d * (lam / 8) := by
      have hid : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) =
          (D₁ + D₂) ^ 2 / 2 - lam ^ 2 / 256 := by field_simp; ring
      linarith
    exact le_of_mul_le_mul_right hmul hlam8
  · intro h
    have hmul : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) ≤ d * (lam / 8) :=
      mul_le_mul_of_nonneg_right h hlam8.le
    have hid : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) =
        (D₁ + D₂) ^ 2 / 2 - lam ^ 2 / 256 := by field_simp; ring
    linarith

/-- The high-frequency two-array Fraunhofer approximation exceeds the exact $\pi/8$ threshold by
$\lambda / 32$. -/
theorem fraunhofer_approx_excess (D₁ D₂ lam : ℝ) :
    twoArrayFraunhoferDist D₁ D₂ lam - exactTwoArrayFraunhoferDist D₁ D₂ lam = lam / 32 := by
  rw [twoArrayFraunhoferDist_def, exactTwoArrayFraunhoferDist_def]
  ring

/-- Staying at or beyond the high-frequency two-array Fraunhofer distance strictly enforces a phase
discrepancy below $\pi/8$. -/
theorem fraunhofer_approx_sufficient {D₁ D₂ d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (hf : twoArrayFraunhoferDist D₁ D₂ lam ≤ d) :
    phaseDiscrepancy D₁ D₂ d lam < Real.pi / 8 := by
  have hexact : exactTwoArrayFraunhoferDist D₁ D₂ lam < d := by
    linarith [fraunhofer_approx_excess D₁ D₂ lam]
  have hquad : (D₁ + D₂) ^ 2 / 2 < d * lam / 8 + lam ^ 2 / 256 := by
    rw [exactTwoArrayFraunhoferDist_def] at hexact
    have hlam8 : 0 < lam / 8 := by linarith
    have hmul : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) < d * (lam / 8) :=
      mul_lt_mul_of_pos_right hexact hlam8
    have hid : (4 * (D₁ + D₂) ^ 2 / lam - lam / 32) * (lam / 8) =
        (D₁ + D₂) ^ 2 / 2 - lam ^ 2 / 256 := by field_simp; ring
    linarith
  have hsqrt : longestRay D₁ D₂ d < d + lam / 16 := by
    rw [longestRay_eq_sqrt, Real.sqrt_lt' (by linarith)]
    have hsq : (d + lam / 16) ^ 2 = d ^ 2 + (d * lam / 8 + lam ^ 2 / 256) := by ring
    linarith
  have hdiff : longestRay D₁ D₂ d - d < lam / 16 := by linarith
  have hcoeff : 0 < 2 * Real.pi / lam := div_pos (mul_pos two_pos Real.pi_pos) hlam
  have hmul : (2 * Real.pi / lam) * (longestRay D₁ D₂ d - d) <
      (2 * Real.pi / lam) * (lam / 16) :=
    mul_lt_mul_of_pos_left hdiff hcoeff
  have hid : (2 * Real.pi / lam) * (lam / 16) = Real.pi / 8 := by field_simp; norm_num
  rw [phaseDiscrepancy_def]
  linarith

/-! ### Reduction to Single-Array and Symmetric Fraunhofer Distances -/

/-- Expression of `twoArrayFraunhoferDist` in terms of the array diagonals
`arrayDiagonal D₁` and `arrayDiagonal D₂`. -/
theorem twoArrayFraunhoferDist_eq_arrayDiagonal (D₁ D₂ lam : ℝ) :
    twoArrayFraunhoferDist D₁ D₂ lam = 2 * (arrayDiagonal D₁ + arrayDiagonal D₂) ^ 2 / lam := by
  rw [twoArrayFraunhoferDist_def]
  have hsq : ((arrayDiagonal D₁ + arrayDiagonal D₂) / 2) ^ 2 = (D₁ + D₂) ^ 2 / 2 := by
    rw [arrayDiagonal_add_div_two, transverseHalfSum_sq]
  have hsq' : (arrayDiagonal D₁ + arrayDiagonal D₂) ^ 2 = 2 * (D₁ + D₂) ^ 2 := by linarith
  rw [hsq']
  ring

/-- When the receive antenna is a point (`D₂ = 0`), the two-array Fraunhofer distance reduces to
the classical single-aperture Fraunhofer distance of the square array diagonal
`arrayDiagonal D`. -/
theorem twoArrayFraunhoferDist_single_eq (D lam : ℝ) :
    twoArrayFraunhoferDist D 0 lam = singleArrayFraunhoferDist (arrayDiagonal D) lam := by
  rw [twoArrayFraunhoferDist_def, singleArrayFraunhoferDist_def, arrayDiagonal_def, mul_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- Symmetric point-transmit specialization (`D₁ = 0`) of `twoArrayFraunhoferDist`. -/
theorem twoArrayFraunhoferDist_zero_left (D lam : ℝ) :
    twoArrayFraunhoferDist 0 D lam = singleArrayFraunhoferDist (arrayDiagonal D) lam := by
  rw [twoArrayFraunhoferDist_def, singleArrayFraunhoferDist_def, arrayDiagonal_def, mul_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- For two identical square arrays of side length `D`, `twoArrayFraunhoferDist D D lam` is
four times the single-array Fraunhofer distance of the diagonal `arrayDiagonal D` (equivalently,
eight times `singleArrayFraunhoferDist D lam`). -/
theorem twoArrayFraunhoferDist_symmetric_eq (D lam : ℝ) :
    twoArrayFraunhoferDist D D lam = 4 * singleArrayFraunhoferDist (arrayDiagonal D) lam := by
  rw [twoArrayFraunhoferDist_def, singleArrayFraunhoferDist_def, arrayDiagonal_def, mul_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- Equivalent side-length form for identical square arrays:
`twoArrayFraunhoferDist D D lam = 8 * singleArrayFraunhoferDist D lam`. -/
theorem twoArrayFraunhoferDist_symmetric_eq_eight (D lam : ℝ) :
    twoArrayFraunhoferDist D D lam = 8 * singleArrayFraunhoferDist D lam := by
  rw [twoArrayFraunhoferDist_def, singleArrayFraunhoferDist_def]
  ring

end Papers.arxiv_2308_04418
