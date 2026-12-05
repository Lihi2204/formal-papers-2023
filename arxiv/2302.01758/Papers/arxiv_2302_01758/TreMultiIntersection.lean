module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.TreImplicit


/-!
# Multiple Boundary Intersections and General Implicit Equations of the TRE Curve

This module formalizes Appendix B (`\label{ap.GIE}`, Eqs. (40)–(45) and Lemma 6 `\label{lema.23}`),
Lemma 3, and Theorem 4 of G. J. Gutierrez Guillen,
E. Aldo Arroyo, P. Mardesic, and D. Sugny, *Signatures of physical constraints in rotating rigid
bodies* (`arXiv:2302.01758v1`).

## Main declarations

* `Papers.arxiv_2302_01758.generalImplicitIntegral`,
  `Papers.arxiv_2302_01758.generalImplicitIntegral_eq_treTrajectoryTime`:
  Appendix B Eqs. (40)–(45).
* `Papers.arxiv_2302_01758.inTreCurve_and_inBoundaryS_iff`,
  `Papers.arxiv_2302_01758.boundaryIntersectionPoint`: exact classification and ordering of all
  intersections between $\mathcal{C}_{a,b}$ and $\mathcal{S}_b$.
* `Papers.arxiv_2302_01758.exists_half_pi_crossing_iff`: Lemma 3.
* `Papers.arxiv_2302_01758.exists_second_boundary_intersection`: Lemma 6.
* `Papers.arxiv_2302_01758.multi_boundary_intersection_of_lt`: Theorem 4.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 6
  (`\label{secphysnonphys}`, lines 494–601) and Appendix B (`\label{ap.GIE}`, lines 825–901).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology
/-! ### Appendix B: General implicit equations after $n$ intersections (Eqs. (40)–(45)) -/

/-- General implicit integral after $n$ intersections between $\mathcal{C}_{a,b}$ and
$\mathcal{S}_b$ (Appendix B, Eqs. (40)–(41)). -/
noncomputable def generalImplicitIntegral (a b : ℝ) (n : ℕ) (c ε : ℝ) : ℝ :=
  if Odd n then
    (∫ ψ in (-(π / 2) + ε)..(-(π / 2) + oscTurningAngle b c), -trigIntegrand a b c ψ) +
      ((2 * (n : ℝ) - 1) *
        ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
          trigIntegrand a b c ψ) +
      (∫ ψ in (π / 2 - oscTurningAngle b c)..(π / 2 - ε), -trigIntegrand a b c ψ)
  else
    (∫ ψ in (-(π / 2) + ε)..(π / 2 - oscTurningAngle b c), trigIntegrand a b c ψ) +
      ((2 * (n : ℝ) - 1) *
        ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
          trigIntegrand a b c ψ) +
      (∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - ε), trigIntegrand a b c ψ)

/-- Definitional expansion of `generalImplicitIntegral`. -/
theorem generalImplicitIntegral_def (a b : ℝ) (n : ℕ) (c ε : ℝ) :
    generalImplicitIntegral a b n c ε =
      if Odd n then
        (∫ ψ in (-(π / 2) + ε)..(-(π / 2) + oscTurningAngle b c), -trigIntegrand a b c ψ) +
          ((2 * (n : ℝ) - 1) *
            ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
              trigIntegrand a b c ψ) +
          (∫ ψ in (π / 2 - oscTurningAngle b c)..(π / 2 - ε), -trigIntegrand a b c ψ)
      else
        (∫ ψ in (-(π / 2) + ε)..(π / 2 - oscTurningAngle b c), trigIntegrand a b c ψ) +
          ((2 * (n : ℝ) - 1) *
            ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
              trigIntegrand a b c ψ) +
          (∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - ε), trigIntegrand a b c ψ) :=
  rfl

/-- Equivalence of the general implicit integrals (Eqs. (40)–(41)) with `treTrajectoryTime`:
for $c \in (-b, 0)$ and $\varepsilon \in [\varepsilon^*, \pi - \varepsilon^*]$,
`generalImplicitIntegral a b n c ε = treTrajectoryTime a b n c ε`. -/
theorem generalImplicitIntegral_eq_treTrajectoryTime {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) (n : ℕ)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) :
    generalImplicitIntegral a b n c ε = treTrajectoryTime a b n c ε := by
  set εs := oscTurningAngle b c
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hint_pos := intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hc_lo hc_hi
  have hint_neg := intervalIntegrable_trigIntegrand_osc_neg ha hb0 hb1 hc_lo hc_hi
  have hfull : ∫ ψ in (-(π / 2) + εs)..(π / 2 - εs), trigIntegrand a b c ψ =
      incompleteEllipticF a b c (-c / b) := by
    have h := montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_lo hc_hi
    rw [montgomeryPhaseOsc_def] at h
    linarith
  by_cases hodd : Odd n
  · have hdiff : generalImplicitIntegral a b n c ε - secondImplicitIntegral a b c ε =
        2 * ((n : ℝ) - 1) * incompleteEllipticF a b c (-c / b) := by
      rw [generalImplicitIntegral_def, ite_eq_left hodd,
        secondImplicitIntegral_def, hfull]
      ring
    rw [← sub_add_cancel (generalImplicitIntegral a b n c ε) (secondImplicitIntegral a b c ε),
      hdiff, secondImplicitIntegral_eq_treTrajectoryTime_one ha hb0 hb1 hc_lo hc_hi hε,
      treTrajectoryTime_one, treTrajectoryTime_def, hodd.neg_one_pow]
    ring
  · have heven : Even n := Nat.not_odd_iff_even.1 hodd
    rw [generalImplicitIntegral_def, ite_eq_right hodd]
    have hsymm_outer :
        ∫ ψ in (-(π / 2) + ε)..(π / 2 - εs), trigIntegrand a b c ψ =
          ∫ ψ in (-(π / 2) + εs)..(π / 2 - ε), trigIntegrand a b c ψ := by
      have hcomp := intervalIntegral.integral_comp_neg
        (trigIntegrand a b c) (a := -(π / 2) + εs) (b := π / 2 - ε)
      have h1 : -(π / 2 - ε) = -(π / 2) + ε := by ring
      have h2 : -(-(π / 2) + εs) = π / 2 - εs := by ring
      have hfn : (fun x ↦ trigIntegrand a b c (-x)) = trigIntegrand a b c :=
        funext fun x ↦ trigIntegrand_neg a b c x
      rw [h1, h2, hfn] at hcomp
      exact hcomp.symm
    have hsymm_half :
        ∫ ψ in (-(π / 2) + εs)..0, trigIntegrand a b c ψ = halfTreIntegral a b c εs := by
      have hcomp := intervalIntegral.integral_comp_neg
        (trigIntegrand a b c) (a := 0) (b := π / 2 - εs)
      have h1 : -(π / 2 - εs) = -(π / 2) + εs := by ring
      have hfn : (fun x ↦ trigIntegrand a b c (-x)) = trigIntegrand a b c :=
        funext fun x ↦ trigIntegrand_neg a b c x
      rw [neg_zero, h1, hfn, ← halfTreIntegral_def] at hcomp
      exact hcomp.symm
    have hseg_val :
        ∫ ψ in (-(π / 2) + εs)..(π / 2 - ε), trigIntegrand a b c ψ =
          halfTreIntegral a b c εs + halfTreIntegral a b c ε := by
      by_cases hle : ε ≤ π / 2
      · have hint_eps : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε) :=
          hint_pos.mono_set (by
            rw [uIcc_of_le (sub_nonneg.2 hle), uIcc_of_le (sub_nonneg.2 hturn.2.le)]
            exact Icc_subset_Icc_right (sub_le_sub_left hε.1 _))
        have hsp := intervalIntegral.integral_add_adjacent_intervals hint_neg hint_eps
        rw [hsymm_half, ← halfTreIntegral_def] at hsp
        exact hsp.symm
      · push Not at hle
        have hpi_sub_le : π - ε ≤ π / 2 := by linarith
        have hint_eps : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - (π - ε)) :=
          hint_pos.mono_set (by
            rw [uIcc_of_le (sub_nonneg.2 hpi_sub_le), uIcc_of_le (sub_nonneg.2 hturn.2.le)]
            exact Icc_subset_Icc_right (by linarith [hε.2]))
        have hsymm_eps : ∫ ψ in (π / 2 - ε)..0, trigIntegrand a b c ψ =
            ∫ ψ in (0 : ℝ)..(π / 2 - (π - ε)), trigIntegrand a b c ψ := by
          have hcomp := intervalIntegral.integral_comp_neg
            (trigIntegrand a b c) (a := 0) (b := π / 2 - (π - ε))
          have h1 : -(π / 2 - (π - ε)) = π / 2 - ε := by ring
          have hfn : (fun x ↦ trigIntegrand a b c (-x)) = trigIntegrand a b c :=
            funext fun x ↦ trigIntegrand_neg a b c x
          rw [neg_zero, h1, hfn] at hcomp
          exact hcomp.symm
        have hint_low : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε) 0 :=
          hint_neg.mono_set (by
            rw [uIcc_of_le (by linarith [hturn.2] : -(π / 2) + εs ≤ 0),
              uIcc_of_le (by linarith : π / 2 - ε ≤ 0)]
            exact Icc_subset_Icc_left (by linarith [hε.2]))
        have hint_hi : IntervalIntegrable (trigIntegrand a b c) volume
            (-(π / 2) + εs) (π / 2 - ε) :=
          hint_neg.mono_set (by
            rw [uIcc_of_le (by linarith [hturn.2] : -(π / 2) + εs ≤ 0),
              uIcc_of_le (by linarith [hε.2] : -(π / 2) + εs ≤ π / 2 - ε)]
            exact Icc_subset_Icc_right (by linarith))
        have hsp := intervalIntegral.integral_add_adjacent_intervals hint_hi hint_low
        rw [hsymm_half, hsymm_eps, ← halfTreIntegral_def, halfTreIntegral_pi_sub] at hsp
        linarith
    rw [hsymm_outer, hseg_val, hfull, treTrajectoryTime_def, heven.neg_one_pow]
    have h2 := halfTreIntegral_oscTurningAngle ha hb0 hc_lo hc_hi
    linarith

/-- **Appendix B, Eq. (42)**: For $n$ odd and $\varepsilon \in [\varepsilon^*, \pi/2]$,
`generalImplicitIntegral a b n c ε = 2 n F_{a,b}(c, -c/b) - F_{a,b}(c, \sin^2\varepsilon)`. -/
theorem generalImplicitIntegral_odd_le_pi_div_two {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) {n : ℕ} (hodd : Odd n)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π / 2)) :
    generalImplicitIntegral a b n c ε =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) - incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨hε.1, hε.2.trans (by linarith [hturn.2])⟩
  rw [generalImplicitIntegral_eq_treTrajectoryTime ha hb0 hb1 hc_lo hc_hi n hmem,
    treTrajectoryTime_def, hodd.neg_one_pow,
    two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c (hturn.1.le.trans hε.1) hε.2]
  ring

/-- **Appendix B, Eq. (43)**: For $n$ odd and $\varepsilon \in [\pi/2, \pi - \varepsilon^*]$,
`generalImplicitIntegral a b n c ε = 2 n F_{a,b}(c, -c/b) + F_{a,b}(c, \sin^2\varepsilon)`. -/
theorem generalImplicitIntegral_odd_pi_div_two_le {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) {n : ℕ} (hodd : Odd n)
    (hε : ε ∈ Icc (π / 2) (π - oscTurningAngle b c)) :
    generalImplicitIntegral a b n c ε =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) + incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨(by linarith [hturn.2] : oscTurningAngle b c ≤ π / 2).trans hε.1, hε.2⟩
  have hpi_sub : π - ε ∈ Icc 0 (π / 2) :=
    ⟨by linarith [hε.2, hturn.1], by linarith [hε.1]⟩
  rw [generalImplicitIntegral_eq_treTrajectoryTime ha hb0 hb1 hc_lo hc_hi n hmem,
    treTrajectoryTime_def, hodd.neg_one_pow]
  have hsymm : halfTreIntegral a b c ε = -halfTreIntegral a b c (π - ε) := by
    have := halfTreIntegral_pi_sub a b c ε
    linarith
  have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hpi_sub.1 hpi_sub.2
  rw [sin_pi_sub] at h2
  rw [hsymm]
  linarith

/-- **Appendix B, Eq. (44)**: For $n$ even and $\varepsilon \in [\pi/2, \pi - \varepsilon^*]$,
`generalImplicitIntegral a b n c ε = 2 n F_{a,b}(c, -c/b) - F_{a,b}(c, \sin^2\varepsilon)`. -/
theorem generalImplicitIntegral_even_pi_div_two_le {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) {n : ℕ} (heven : Even n)
    (hε : ε ∈ Icc (π / 2) (π - oscTurningAngle b c)) :
    generalImplicitIntegral a b n c ε =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) - incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨(by linarith [hturn.2] : oscTurningAngle b c ≤ π / 2).trans hε.1, hε.2⟩
  have hpi_sub : π - ε ∈ Icc 0 (π / 2) :=
    ⟨by linarith [hε.2, hturn.1], by linarith [hε.1]⟩
  rw [generalImplicitIntegral_eq_treTrajectoryTime ha hb0 hb1 hc_lo hc_hi n hmem,
    treTrajectoryTime_def, heven.neg_one_pow]
  have hsymm : halfTreIntegral a b c ε = -halfTreIntegral a b c (π - ε) := by
    have := halfTreIntegral_pi_sub a b c ε
    linarith
  have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hpi_sub.1 hpi_sub.2
  rw [sin_pi_sub] at h2
  rw [hsymm]
  linarith

/-- **Appendix B, Eq. (45)**: For $n$ even and $\varepsilon \in [\varepsilon^*, \pi/2]$,
`generalImplicitIntegral a b n c ε = 2 n F_{a,b}(c, -c/b) + F_{a,b}(c, \sin^2\varepsilon)`. -/
theorem generalImplicitIntegral_even_le_pi_div_two {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) {n : ℕ} (heven : Even n)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π / 2)) :
    generalImplicitIntegral a b n c ε =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) + incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨hε.1, hε.2.trans (by linarith [hturn.2])⟩
  rw [generalImplicitIntegral_eq_treTrajectoryTime ha hb0 hb1 hc_lo hc_hi n hmem,
    treTrajectoryTime_def, heven.neg_one_pow,
    two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c (hturn.1.le.trans hε.1) hε.2]
  ring

/-! ### Exact classification of all intersections between $\mathcal{C}_{a,b}$ and $\mathcal{S}_b$ -/

private lemma exists_unique_diagEllipticF_eq_of_gt_pi_mul_I {a b y : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hy : π * geometricConstI a b < y) :
    ∃! u ∈ Ioo (0 : ℝ) 1, incompleteEllipticF a b (-b * u) u = y := by
  have hanti := strictAntiOn_diagEllipticF ha hb0 hb1
  have hcont := continuousOn_diagEllipticF ha hb0 hb1
  have hlim0 : Tendsto (diagEllipticF a b) (𝓝[>] 0) atTop := by
    refine (tendsto_incompleteEllipticF_diag_nhdsGT_zero ha hb0 hb1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    rw [diagEllipticF_def, ite_eq_right hu.2.ne]
  have hval1 : diagEllipticF a b 1 = π * geometricConstI a b := by
    rw [diagEllipticF_def, ite_eq_left rfl]
  have hev := (hlim0.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨ulo, hgt, hulo⟩ := hev.exists
  obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc' hulo.2.le
    (hcont.mono (Icc_subset_Ioc hulo.1 le_rfl)) ⟨by linarith [hval1], hgt.le⟩
  have hu0 : 0 < u := hulo.1.trans_le hu_icc.1
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne hu_icc.2 ?_
    rintro rfl
    linarith [hval1]
  rw [diagEllipticF_def, ite_eq_right hu1.ne] at hu_eq
  refine ⟨u, ⟨⟨hu0, hu1⟩, hu_eq⟩, fun u' hu' ↦ ?_⟩
  have hd' : diagEllipticF a b u' = y := by
    rw [diagEllipticF_def, ite_eq_right hu'.1.2.ne]; exact hu'.2
  have hd : diagEllipticF a b u = y := by
    rw [diagEllipticF_def, ite_eq_right hu1.ne]; exact hu_eq
  exact hanti.injOn ⟨hu'.1.1, hu'.1.2.le⟩ ⟨hu0, hu1.le⟩ (hd'.trans hd.symm)

/-- Complete characterization of all intersection points between $\mathcal{C}_{a,b}$ and
$\mathcal{S}_b$: $(c, \varepsilon) \in \mathcal{C}_{a,b} \cap \mathcal{S}_b$ if and only if there
exist $k \ge 1$ and $u \in (0, 1)$ such that $F_{a,b}(-bu, u) = \frac{2\pi}{2k - 1}$, $c = -bu$,
and $\varepsilon = \arcsin\sqrt{u}$ (for $k$ odd) or $\varepsilon = \pi - \arcsin\sqrt{u}$ (for $k$
even). -/
theorem inTreCurve_and_inBoundaryS_iff {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    (inTreCurve a b c ε ∧ inBoundaryS b c ε) ↔
      ∃ (k : ℕ) (u : ℝ), 1 ≤ k ∧ u ∈ Ioo 0 1 ∧
        incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1) ∧
        c = -b * u ∧
        ε = if Odd k then arcsin √u else π - arcsin √u := by
  constructor
  · rintro ⟨htre, hS⟩
    by_cases hc : 0 ≤ c
    · obtain ⟨hc_mem, hε_mem, _⟩ := (inTreCurve_of_nonneg hc).1 htre
      rw [inBoundaryS_def] at hS
      have hsin_nn : 0 ≤ sin ε ^ 2 := sq_nonneg _
      have hneg : -b * sin ε ^ 2 ≤ 0 := by nlinarith
      have hc0 : c = 0 := by linarith [hc_mem.1]
      have hsin0 : sin ε ^ 2 = 0 := by nlinarith
      have hsin_eq : sin ε = 0 := sq_eq_zero_iff.1 hsin0
      have hε0 : ε = 0 := by
        by_contra hne
        have hpos : 0 < sin ε :=
          sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hε_mem.1 (Ne.symm hne))
            (by linarith [hε_mem.2, Real.pi_pos])
        linarith
      subst hc0; subst hε0
      have hsep := inTreCurve_zero_separatrixTreDefect ha hb0 hb1
      have hmem := separatrixTreDefect_mem_Ioo ha hb0 hb1
      have heq := treCurve_unique_of_mem_Icc ha hb0 hb1 htre hsep
      linarith [hmem.1]
    · push Not at hc
      obtain ⟨hc_mem, hε_mem, n, hbr, heq_time⟩ := (inTreCurve_of_neg hc).1 htre
      set u := -c / b
      have hu0 : 0 < u := div_pos (neg_pos.2 hc) hb0
      have hu1 : u < 1 := by
        rw [div_lt_one hb0]
        linarith [hc_mem.1]
      have hc_eq : c = -b * u := by
        unfold u
        have hb_ne : b ≠ 0 := hb0.ne'
        field_simp
      rw [inBoundaryS_def] at hS
      have hsin_sq : sin ε ^ 2 = u := by
        unfold u
        rw [eq_div_iff hb0.ne']
        linarith
      have hturn_eq : oscTurningAngle b c = arcsin √u := by
        rw [hc_eq]
        exact oscTurningAngle_neg_mul hb0 hu0 hu1
      have hpos_arc : 0 < arcsin √u := arcsin_pos.2 (Real.sqrt_pos.2 hu0)
      have hlt_pi2 : arcsin √u < π / 2 :=
        arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by linarith [hu1]))
      have hF_eq : incompleteEllipticF a b c (-c / b) = incompleteEllipticF a b (-b * u) u := by
        have hb_ne : b ≠ 0 := hb0.ne'
        have hdiv : -(-b * u) / b = u := by field_simp
        rw [hc_eq, hdiv]
      have hF_pos : 0 < incompleteEllipticF a b (-b * u) u := by
        rw [← hF_eq]
        exact incompleteEllipticF_osc_pos ha hb0 hb1 hc_mem.1 hc_mem.2
      by_cases hle : ε ≤ π / 2
      · have hε_eq : ε = arcsin √u := by
          refine sin_sq_strictMonoOn_Icc.injOn ⟨by linarith [hturn_eq ▸ hε_mem.1], hle⟩
            ⟨hpos_arc.le, hlt_pi2.le⟩ ?_
          rw [hsin_sq, sin_arcsin (by linarith [Real.sqrt_nonneg u])
            (Real.sqrt_le_one.2 hu1.le), Real.sq_sqrt hu0.le]
        have hhalf : 2 * halfTreIntegral a b c ε = incompleteEllipticF a b (-b * u) u := by
          rw [hc_eq, hε_eq, two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u)
            hpos_arc.le hlt_pi2.le,
            sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu1.le),
            Real.sq_sqrt hu0.le]
        rw [treTrajectoryTime_def, hF_eq, hhalf] at heq_time
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hpow : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [hpow] at heq_time
          refine ⟨2 * m + 1, u, by omega, ⟨hu0, hu1⟩, ?_, hc_eq, ?_⟩
          · have hden : 2 * ((2 * m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
            rw [eq_div_iff hden]
            push_cast at heq_time ⊢
            linarith
          · have hodd_k : Odd (2 * m + 1) := ⟨m, rfl⟩
            rw [ite_eq_left hodd_k, hε_eq]
        · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [hpow] at heq_time
          refine ⟨2 * m + 1, u, by omega, ⟨hu0, hu1⟩, ?_, hc_eq, ?_⟩
          · have hden : 2 * ((2 * m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
            rw [eq_div_iff hden]
            push_cast at heq_time ⊢
            linarith
          · have hodd_k : Odd (2 * m + 1) := ⟨m, rfl⟩
            rw [ite_eq_left hodd_k, hε_eq]
      · push Not at hle
        have hhi : ε ≤ π - arcsin √u := hturn_eq ▸ hε_mem.2
        have hpi_sub_mem : π - ε ∈ Icc 0 (π / 2) := ⟨by linarith [hhi, hpos_arc], by linarith⟩
        have hsin_pi : sin (π - ε) ^ 2 = u := by rw [sin_pi_sub, hsin_sq]
        have heq_sub : π - ε = arcsin √u := by
          refine sin_sq_strictMonoOn_Icc.injOn hpi_sub_mem ⟨hpos_arc.le, hlt_pi2.le⟩ ?_
          rw [hsin_pi, sin_arcsin (by linarith [Real.sqrt_nonneg u])
            (Real.sqrt_le_one.2 hu1.le), Real.sq_sqrt hu0.le]
        have hε_eq : ε = π - arcsin √u := by linarith
        have hhalf : 2 * halfTreIntegral a b c ε = -incompleteEllipticF a b (-b * u) u := by
          have hsymm := halfTreIntegral_pi_sub a b c ε
          rw [hc_eq, hε_eq] at hsymm ⊢
          have hsub_pi : π - (π - arcsin √u) = arcsin √u := by ring
          rw [hsub_pi] at hsymm
          have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u)
            hpos_arc.le hlt_pi2.le
          rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu1.le),
            Real.sq_sqrt hu0.le] at h2
          linarith
        rw [treTrajectoryTime_def, hF_eq, hhalf] at heq_time
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hpow : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [hpow] at heq_time
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this
            simp only [add_zero, Nat.cast_zero, mul_zero, zero_mul, one_mul, zero_add] at heq_time
            linarith
          refine ⟨2 * m, u, by omega, ⟨hu0, hu1⟩, ?_, hc_eq, ?_⟩
          · have hden : 2 * ((2 * m : ℕ) : ℝ) - 1 ≠ 0 := by
              have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm1
              push_cast; linarith
            rw [eq_div_iff hden]
            push_cast at heq_time ⊢
            linarith
          · have hnot_odd : ¬Odd (2 * m) := Nat.not_odd_iff_even.2 ⟨m, by ring⟩
            rw [ite_eq_right hnot_odd, hε_eq]
        · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [hpow] at heq_time
          refine ⟨2 * m + 2, u, by omega, ⟨hu0, hu1⟩, ?_, hc_eq, ?_⟩
          · have hden : 2 * ((2 * m + 2 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
            rw [eq_div_iff hden]
            push_cast at heq_time ⊢
            linarith
          · have hnot_odd : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
            rw [ite_eq_right hnot_odd, hε_eq]
  · rintro ⟨k, u, hk1, hu, hF_eq, rfl, rfl⟩
    have hc_lo : -b < -b * u := by nlinarith [hu.2]
    have hc_hi : -b * u < 0 := by nlinarith [hu.1]
    have hturn : oscTurningAngle b (-b * u) = arcsin √u :=
      oscTurningAngle_neg_mul hb0 hu.1 hu.2
    have hpos_arc : 0 < arcsin √u := arcsin_pos.2 (Real.sqrt_pos.2 hu.1)
    have hlt_pi2 : arcsin √u < π / 2 :=
      arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by linarith [hu.2]))
    have hF_diag : incompleteEllipticF a b (-b * u) (-(-b * u) / b) =
        incompleteEllipticF a b (-b * u) u := by
      have hb_ne : b ≠ 0 := hb0.ne'
      have hdiv : -(-b * u) / b = u := by field_simp
      rw [hdiv]
    have hden_pos : 0 < 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk1
      linarith
    have hF_mul : (2 * (k : ℝ) - 1) * incompleteEllipticF a b (-b * u) u = 2 * π := by
      rw [hF_eq, mul_div_cancel₀ _ hden_pos.ne']
    have hF_pos : 0 < incompleteEllipticF a b (-b * u) u := by
      rw [hF_eq]
      exact div_pos (by positivity) hden_pos
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hnot_odd : ¬Odd (m + m) := Nat.not_odd_iff_even.2 ⟨m, rfl⟩
      rw [ite_eq_right hnot_odd]
      have hε_mem : π - arcsin √u ∈ Icc (oscTurningAngle b (-b * u))
          (π - oscTurningAngle b (-b * u)) := by
        rw [hturn]
        exact ⟨by linarith, le_rfl⟩
      have hhalf : 2 * halfTreIntegral a b (-b * u) (π - arcsin √u) =
          -incompleteEllipticF a b (-b * u) u := by
        have hsymm := halfTreIntegral_pi_sub a b (-b * u) (π - arcsin √u)
        have hsub : π - (π - arcsin √u) = arcsin √u := by ring
        rw [hsub] at hsymm
        have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u)
          hpos_arc.le hlt_pi2.le
        rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu.2.le),
          Real.sq_sqrt hu.1.le] at h2
        linarith
      set F := incompleteEllipticF a b (-b * u) u
      set mF := (m : ℝ) * F
      have hm_ne : m ≠ 0 := by omega
      have h2m_ne : 2 * m ≠ 0 := by omega
      have hF_mul' : 4 * mF - F = 2 * π := by
        change (2 * ((m + m : ℕ) : ℝ) - 1) * F = 2 * π at hF_mul
        push_cast at hF_mul
        have hlin : (2 * ((m : ℝ) + (m : ℝ)) - 1) * F = 4 * mF - F := by
          dsimp [mF]; ring
        linarith
      have hbr : treBranchCondition a b (2 * m) (-b * u) := by
        rw [treBranchCondition_of_ne_zero h2m_ne, hF_diag]
        push_cast
        have hexp1 : (2 * (2 * (m : ℝ)) - 1) * F = 4 * mF - F := by dsimp [mF]; ring
        have hexp2 : (2 * (2 * (m : ℝ)) + 1) * F = 4 * mF + F := by dsimp [mF]; ring
        rw [hexp1, hexp2]
        refine ⟨?_, ?_⟩ <;> linarith
      have htime : treTrajectoryTime a b (2 * m) (-b * u) (π - arcsin √u) = 2 * π := by
        rw [treTrajectoryTime_def, hF_diag, hhalf, (Even.neg_one_pow ⟨m, two_mul m⟩)]
        change 2 * ((2 * m : ℕ) : ℝ) * F + 1 * (-F) = 2 * π
        push_cast
        have hexp : 2 * (2 * (m : ℝ)) * F + 1 * (-F) = 4 * mF - F := by dsimp [mF]; ring
        linarith
      refine ⟨(inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε_mem, 2 * m, hbr, htime⟩, ?_⟩
      rw [inBoundaryS_def, sin_pi_sub,
        sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu.2.le),
        Real.sq_sqrt hu.1.le]
    · have hodd_k : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [ite_eq_left hodd_k]
      have hε_mem : arcsin √u ∈ Icc (oscTurningAngle b (-b * u))
          (π - oscTurningAngle b (-b * u)) := by
        rw [hturn]
        exact ⟨le_rfl, by linarith⟩
      have hhalf : 2 * halfTreIntegral a b (-b * u) (arcsin √u) =
          incompleteEllipticF a b (-b * u) u := by
        rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u)
          hpos_arc.le hlt_pi2.le,
          sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu.2.le),
          Real.sq_sqrt hu.1.le]
      set F := incompleteEllipticF a b (-b * u) u
      set mF := (m : ℝ) * F
      have hF_mul' : 4 * mF + F = 2 * π := by
        change (2 * ((2 * m + 1 : ℕ) : ℝ) - 1) * F = 2 * π at hF_mul
        push_cast at hF_mul
        have hlin : (2 * (2 * (m : ℝ) + 1) - 1) * F = 4 * mF + F := by
          dsimp [mF]; ring
        linarith
      have hbr : treBranchCondition a b (2 * m) (-b * u) := by
        rw [treBranchCondition_def]
        split_ifs with h2m0
        · have hm0 : m = 0 := by omega
          subst hm0
          simp only [mF, Nat.cast_zero, zero_mul, mul_zero, zero_add] at hF_mul'
          rw [hF_diag]
          change 2 * π ≤ F
          linarith
        · rw [hF_diag]
          push_cast
          have hexp1 : (2 * (2 * (m : ℝ)) - 1) * F = 4 * mF - F := by dsimp [mF]; ring
          have hexp2 : (2 * (2 * (m : ℝ)) + 1) * F = 4 * mF + F := by dsimp [mF]; ring
          rw [hexp1, hexp2]
          refine ⟨?_, ?_⟩ <;> linarith
      have htime : treTrajectoryTime a b (2 * m) (-b * u) (arcsin √u) = 2 * π := by
        rw [treTrajectoryTime_def, hF_diag, hhalf, (Even.neg_one_pow ⟨m, two_mul m⟩)]
        change 2 * ((2 * m : ℕ) : ℝ) * F + 1 * F = 2 * π
        push_cast
        have hexp : 2 * (2 * (m : ℝ)) * F + 1 * F = 4 * mF + F := by dsimp [mF]; ring
        linarith
      exact ⟨(inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε_mem, 2 * m, hbr, htime⟩,
        (inBoundaryS_arcsin_sqrt_iff hu.1.le hu.2.le).2 rfl⟩

/-- Existence and uniqueness of the $k$-th boundary intersection parameter $u_k \in (0, 1)$
satisfying $F_{a,b}(-b u_k, u_k) = \frac{2\pi}{2k - 1}$ when
$\mathcal{I}(a,b) < \frac{2}{2k - 1}$. -/
theorem exists_unique_boundaryIntersection_param {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {k : ℕ} (hk : 1 ≤ k) (hI : geometricConstI a b < 2 / (2 * (k : ℝ) - 1)) :
    ∃! u ∈ Ioo (0 : ℝ) 1, incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1) := by
  have hden : 0 < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
    linarith
  have hy : π * geometricConstI a b < 2 * π / (2 * (k : ℝ) - 1) := by
    rw [lt_div_iff₀ hden]
    have hmul : geometricConstI a b * (2 * (k : ℝ) - 1) < 2 := (lt_div_iff₀ hden).1 hI
    nlinarith [Real.pi_pos]
  exact exists_unique_diagEllipticF_eq_of_gt_pi_mul_I ha hb0 hb1 hy

/-- The $k$-th intersection point $(c_k, \varepsilon_k) \in \mathcal{C}_{a,b} \cap \mathcal{S}_b$
for $k \ge 1$ when $\mathcal{I}(a,b) < \frac{2}{2k - 1}$. -/
noncomputable def boundaryIntersectionPoint (a b : ℝ) (k : ℕ) : ℝ × ℝ :=
  let u := Classical.epsilon fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1)
  (-b * u, if Odd k then arcsin √u else π - arcsin √u)

/-- Definitional expansion of `boundaryIntersectionPoint`. -/
theorem boundaryIntersectionPoint_def (a b : ℝ) (k : ℕ) :
    boundaryIntersectionPoint a b k =
      let u := Classical.epsilon fun u ↦
        u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1)
      (-b * u, if Odd k then arcsin √u else π - arcsin √u) :=
  rfl

theorem boundaryIntersectionPoint_spec {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {k : ℕ} (hk : 1 ≤ k) (hI : geometricConstI a b < 2 / (2 * (k : ℝ) - 1)) :
    let p := boundaryIntersectionPoint a b k
    p.1 ∈ Ioo (-b) 0 ∧ inTreCurve a b p.1 p.2 ∧ inBoundaryS b p.1 p.2 := by
  dsimp only
  obtain ⟨u₀, hu₀, _⟩ := exists_unique_boundaryIntersection_param ha hb0 hb1 hk hI
  set u := Classical.epsilon fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1)
  have hu : u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1) :=
    Classical.epsilon_spec (p := fun u ↦
      u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1))
      ⟨u₀, hu₀⟩
  rw [boundaryIntersectionPoint_def]
  dsimp only
  refine ⟨⟨by nlinarith [hu.1.2], by nlinarith [hu.1.1]⟩, ?_⟩
  exact (inTreCurve_and_inBoundaryS_iff ha hb0 hb1).2 ⟨k, u, hk, hu.1, hu.2, rfl, rfl⟩

theorem boundaryIntersectionPoint_fst_strictAnti {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hI₂ : geometricConstI a b < 2 / (2 * (k₂ : ℝ) - 1)) :
    (boundaryIntersectionPoint a b k₂).1 < (boundaryIntersectionPoint a b k₁).1 := by
  have hden₁ : 0 < 2 * (k₁ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k₁ : ℝ) := Nat.one_le_cast.2 hk₁
    linarith
  have hden₂ : 0 < 2 * (k₂ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k₂ : ℝ) := Nat.one_le_cast.2 (hk₁.trans hlt.le)
    linarith
  have hden_lt : 2 * (k₁ : ℝ) - 1 < 2 * (k₂ : ℝ) - 1 := by
    have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.2 hlt
    linarith
  have hI₁ : geometricConstI a b < 2 / (2 * (k₁ : ℝ) - 1) :=
    hI₂.trans (div_lt_div_of_pos_left zero_lt_two hden₁ hden_lt)
  obtain ⟨u₁₀, hu₁₀, _⟩ := exists_unique_boundaryIntersection_param ha hb0 hb1 hk₁ hI₁
  obtain ⟨u₂₀, hu₂₀, _⟩ :=
    exists_unique_boundaryIntersection_param ha hb0 hb1 (hk₁.trans hlt.le) hI₂
  set u₁ := Classical.epsilon fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k₁ : ℝ) - 1)
  set u₂ := Classical.epsilon fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k₂ : ℝ) - 1)
  have hu₁ := Classical.epsilon_spec (p := fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k₁ : ℝ) - 1))
    ⟨u₁₀, hu₁₀⟩
  have hu₂ := Classical.epsilon_spec (p := fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k₂ : ℝ) - 1))
    ⟨u₂₀, hu₂₀⟩
  have hF_lt : incompleteEllipticF a b (-b * u₂) u₂ < incompleteEllipticF a b (-b * u₁) u₁ := by
    rw [hu₁.2, hu₂.2]
    exact div_lt_div_of_pos_left (by positivity) hden₁ hden_lt
  have hu_lt : u₁ < u₂ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hF_lt
      exact lt_irrefl _ hF_lt
    · have hanti := strictAntiOn_incompleteEllipticF_diag ha hb0 hb1
      have := hanti ⟨hu₂.1.1, hu₂.1.2.le⟩ ⟨hu₁.1.1, hu₁.1.2.le⟩ hgt
      dsimp only at this
      linarith
  rw [boundaryIntersectionPoint_def, boundaryIntersectionPoint_def]
  dsimp only
  nlinarith

/-! ### Lemma 3, Lemma 6,
and Theorem 4 -/

private lemma exists_half_pi_crossing_between {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {k : ℕ} (hk : 1 ≤ k) (hI : geometricConstI a b < 1 / (k : ℝ)) :
    let ck := (boundaryIntersectionPoint a b k).1
    let cnext := if geometricConstI a b < 2 / (2 * (k : ℝ) + 1) then
      (boundaryIntersectionPoint a b (k + 1)).1 else -b
    ∃ cstar ∈ Ioo cnext ck, inTreCurve a b cstar (π / 2) := by
  dsimp only
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hden1 : 0 < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
    linarith
  have hI_k : geometricConstI a b < 2 / (2 * (k : ℝ) - 1) := by
    refine hI.trans ?_
    rw [div_lt_div_iff₀ hk_pos hden1]
    linarith
  obtain ⟨uk₀, huk₀, _⟩ := exists_unique_boundaryIntersection_param ha hb0 hb1 hk hI_k
  set uk := Classical.epsilon fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1)
  have huk := Classical.epsilon_spec (p := fun u ↦
    u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b (-b * u) u = 2 * π / (2 * (k : ℝ) - 1))
    ⟨uk₀, huk₀⟩
  have hy : π * geometricConstI a b < π / (k : ℝ) := by
    rw [lt_div_iff₀ hk_pos]
    have : geometricConstI a b * (k : ℝ) < 1 := (lt_div_iff₀ hk_pos).1 hI
    nlinarith [Real.pi_pos]
  obtain ⟨ustar, ⟨hustar_mem, hustar_eq⟩, _⟩ :=
    exists_unique_diagEllipticF_eq_of_gt_pi_mul_I ha hb0 hb1 hy
  have hanti := strictAntiOn_incompleteEllipticF_diag ha hb0 hb1
  have huk_lt_ustar : uk < ustar := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have huk_eq : incompleteEllipticF a b (-b * uk) uk = 2 * π / (2 * (k : ℝ) - 1) := huk.2
      rw [← heq] at huk_eq
      rw [huk_eq] at hustar_eq
      rw [div_eq_div_iff hden1.ne' hk_pos.ne'] at hustar_eq
      nlinarith [Real.pi_pos]
    · have := hanti ⟨hustar_mem.1, hustar_mem.2.le⟩ ⟨huk.1.1, huk.1.2.le⟩ hgt
      dsimp only at this
      rw [huk.2, hustar_eq, div_lt_div_iff₀ hden1 hk_pos] at this
      nlinarith [Real.pi_pos]
  set cstar := -b * ustar
  have hcstar_lo : -b < cstar := by unfold cstar; nlinarith [hustar_mem.2]
  have hcstar_hi : cstar < 0 := by unfold cstar; nlinarith [hustar_mem.1]
  have hck_eq : (boundaryIntersectionPoint a b k).1 = -b * uk := by
    rw [boundaryIntersectionPoint_def]
  have hcstar_lt_ck : cstar < (boundaryIntersectionPoint a b k).1 := by
    rw [hck_eq]; unfold cstar; nlinarith
  have hF_cstar : incompleteEllipticF a b cstar (-cstar / b) = π / (k : ℝ) := by
    have hb_ne : b ≠ 0 := hb0.ne'
    have hdiv : -cstar / b = ustar := by unfold cstar; field_simp
    rw [hdiv]
    exact hustar_eq
  have hbr : treBranchCondition a b k cstar := by
    rw [treBranchCondition_of_ne_zero (by omega), hF_cstar]
    refine ⟨?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ hk_pos]
      nlinarith [Real.pi_pos]
    · rw [← mul_div_assoc, le_div_iff₀ hk_pos]
      nlinarith [Real.pi_pos]
  have htime : treTrajectoryTime a b k cstar (π / 2) = 2 * π := by
    rw [treTrajectoryTime_def, hF_cstar, halfTreIntegral_def, sub_self,
      intervalIntegral.integral_same, mul_zero, mul_zero, add_zero]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hturn := oscTurningAngle_mem_Ioo hb0 hcstar_lo hcstar_hi
  have htre_cstar : inTreCurve a b cstar (π / 2) :=
    (inTreCurve_of_neg hcstar_hi).2 ⟨⟨hcstar_lo, hcstar_hi⟩,
      ⟨hturn.2.le, by linarith [hturn.2]⟩, k, hbr, htime⟩
  refine ⟨cstar, ⟨?_, hcstar_lt_ck⟩, htre_cstar⟩
  split_ifs with hI_next
  · have hk1 : 1 ≤ k + 1 := by omega
    have hden2 : 0 < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hI_next' : geometricConstI a b < 2 / (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
      push_cast; convert hI_next using 2; ring
    obtain ⟨un₀, hun₀, _⟩ := exists_unique_boundaryIntersection_param ha hb0 hb1 hk1 hI_next'
    set un := Classical.epsilon fun u ↦
      u ∈ Ioo (0 : ℝ) 1 ∧
        incompleteEllipticF a b (-b * u) u = 2 * π / (2 * ((k + 1 : ℕ) : ℝ) - 1)
    have hun := Classical.epsilon_spec (p := fun u ↦
      u ∈ Ioo (0 : ℝ) 1 ∧
        incompleteEllipticF a b (-b * u) u = 2 * π / (2 * ((k + 1 : ℕ) : ℝ) - 1))
      ⟨un₀, hun₀⟩
    have hustar_lt_un : ustar < un := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · have hun_eq : incompleteEllipticF a b (-b * un) un =
            2 * π / (2 * ((k + 1 : ℕ) : ℝ) - 1) := hun.2
        rw [heq] at hun_eq
        rw [hun_eq] at hustar_eq
        rw [div_eq_div_iff hden2.ne' hk_pos.ne'] at hustar_eq
        push_cast at hustar_eq
        nlinarith [Real.pi_pos]
      · have := hanti ⟨hun.1.1, hun.1.2.le⟩ ⟨hustar_mem.1, hustar_mem.2.le⟩ hgt
        dsimp only at this
        rw [hun.2, hustar_eq, div_lt_div_iff₀ hk_pos hden2] at this
        push_cast at this
        nlinarith [Real.pi_pos]
    rw [boundaryIntersectionPoint_def]
    dsimp only
    unfold cstar
    nlinarith
  · exact hcstar_lo

/-- **Lemma 3**: For $(a, b) \in (0, \infty) \times (0, 1)$, there exist an
intersection point $(c_1, \varepsilon_1) \in \mathcal{C}_{a,b} \cap \mathcal{S}_b$ and a half-turn
point $(c^*, \pi/2) \in \mathcal{C}_{a,b}$ with $c^* \in (c_2, c_1)$ (where $c_2$ is the second
intersection coordinate when $\mathcal{I}(a,b) < 2/3$ and $-b$ otherwise) if and only if
$\mathcal{I}(a,b) < 1$. -/
theorem exists_half_pi_crossing_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    (∃ c₁ ε₁ cstar, inTreCurve a b c₁ ε₁ ∧ inBoundaryS b c₁ ε₁ ∧
      cstar ∈ Ioo (if geometricConstI a b < 2 / 3 then
        (boundaryIntersectionPoint a b 2).1 else -b) c₁ ∧
      inTreCurve a b cstar (π / 2)) ↔
    geometricConstI a b < 1 := by
  constructor
  · rintro ⟨c₁, ε₁, cstar, htre₁, hS₁, hcstar_mem, htre_star⟩
    obtain ⟨hcstar_lo, hcstar_hi⟩ : -b < cstar ∧ cstar < 0 := by
      have hp₁ := (inTreCurve_and_inBoundaryS_iff ha hb0 hb1).1 ⟨htre₁, hS₁⟩
      obtain ⟨k, u, hk1, hu, _, rfl, _⟩ := hp₁
      refine ⟨?_, hcstar_mem.2.trans (by nlinarith [hu.1])⟩
      split_ifs at hcstar_mem with hI23
      · have hspec2 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 2) (by norm_num)
          (by norm_num; exact hI23)
        exact hspec2.1.1.trans hcstar_mem.1
      · exact hcstar_mem.1
    obtain ⟨_, _, n, hbr, htime⟩ := (inTreCurve_of_neg hcstar_hi).1 htre_star
    rw [treTrajectoryTime_def, halfTreIntegral_def, sub_self,
      intervalIntegral.integral_same, mul_zero, mul_zero, add_zero] at htime
    have hF_pos := incompleteEllipticF_osc_pos ha hb0 hb1 hcstar_lo hcstar_hi
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      simp at htime
    set ustar := -cstar / b
    have hustar0 : 0 < ustar := div_pos (neg_pos.2 hcstar_hi) hb0
    have hustar1 : ustar < 1 := by
      rw [div_lt_one hb0]
      linarith
    have hcstar_eq : cstar = -b * ustar := by
      unfold ustar
      have hb_ne : b ≠ 0 := hb0.ne'
      field_simp
    have hF_ustar : incompleteEllipticF a b (-b * ustar) ustar = π / (n : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
      rw [← hcstar_eq, eq_div_iff hn_pos.ne']
      linarith
    have hanti := strictAntiOn_diagEllipticF ha hb0 hb1
    have hlt1 := hanti ⟨hustar0, hustar1.le⟩ ⟨zero_lt_one, le_rfl⟩ hustar1
    rw [diagEllipticF_def, ite_eq_left rfl, diagEllipticF_def,
      ite_eq_right hustar1.ne, hF_ustar] at hlt1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn1
    have hpi_le : π / (n : ℝ) ≤ π := div_le_self Real.pi_pos.le hn_ge1
    have hpi : 0 < π := Real.pi_pos
    nlinarith
  · intro hI
    have hI1 : geometricConstI a b < 1 / (1 : ℕ) := by simpa using hI
    have hI_k1 : geometricConstI a b < 2 / (2 * ((1 : ℕ) : ℝ) - 1) := by norm_num; linarith
    have hspec1 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 1) le_rfl hI_k1
    obtain ⟨cstar, hcstar_mem, htre_star⟩ :=
      exists_half_pi_crossing_between ha hb0 hb1 (k := 1) le_rfl hI1
    refine ⟨(boundaryIntersectionPoint a b 1).1, (boundaryIntersectionPoint a b 1).2, cstar,
      hspec1.2.1, hspec1.2.2, ?_, htre_star⟩
    convert hcstar_mem using 2
    norm_num

/-- **Lemma 6**: If $(a, b) \in (0, \infty) \times (0, 1)$ satisfies
$\mathcal{I}(a,b) < \frac{2}{3}$, then below the first intersection point $(c_1, \varepsilon_1)$
there exists another intersection point $(c_{\mathrm{int}}, \varepsilon_{\mathrm{int}}) \in
\mathcal{C}_{a,b} \cap \mathcal{S}_b$ with $c_{\mathrm{int}} \in (-b, c_1)$. -/
theorem exists_second_boundary_intersection {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hI : geometricConstI a b < 2 / 3) :
    ∃ c_int ε_int, c_int ∈ Ioo (-b) (boundaryIntersectionPoint a b 1).1 ∧
      inTreCurve a b c_int ε_int ∧ inBoundaryS b c_int ε_int := by
  have hI2 : geometricConstI a b < 2 / (2 * ((2 : ℕ) : ℝ) - 1) := by norm_num; exact hI
  have hspec2 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := 2) (by norm_num) hI2
  have hlt := boundaryIntersectionPoint_fst_strictAnti ha hb0 hb1 (k₁ := 1) (k₂ := 2)
    le_rfl (by norm_num) hI2
  exact ⟨(boundaryIntersectionPoint a b 2).1, (boundaryIntersectionPoint a b 2).2,
    ⟨hspec2.1.1, hlt⟩, hspec2.2.1, hspec2.2.2⟩

/-- **Theorem 4**: For every $n \in \mathbb{N} \setminus \{0\}$ (`1 ≤ n`),
if $(a, b) \in (0, \infty) \times (0, 1)$ satisfies $\mathcal{I}(a,b) < \frac{2}{2n + 1}$, then:
1. There exist at least $n$ distinct intersection points $(c_k, \varepsilon_k) \in
   \mathcal{C}_{a,b} \cap \mathcal{S}_b$ ($1 \le k \le n$), strictly ordered by
   $-b < c_n < \dots < c_1 < 0$.
2. For the $n$-th intersection point $(c_n, \varepsilon_n)$, there exist $c^* \in (-b, c_n)$ with
   $(c^*, \pi/2) \in \mathcal{C}_{a,b}$ (so $\varepsilon(c^*) = \pi/2$) and another intersection
   point $(c_{\mathrm{int}}, \varepsilon_{\mathrm{int}}) \in \mathcal{C}_{a,b} \cap \mathcal{S}_b$
   with $c_{\mathrm{int}} \in (-b, c_n)$. -/
theorem multi_boundary_intersection_of_lt {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {n : ℕ} (hn : 1 ≤ n) (hI : geometricConstI a b < 2 / (2 * (n : ℝ) + 1)) :
    (∀ k ∈ Icc 1 n,
      let pk := boundaryIntersectionPoint a b k
      pk.1 ∈ Ioo (-b) 0 ∧ inTreCurve a b pk.1 pk.2 ∧ inBoundaryS b pk.1 pk.2) ∧
    (∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → k₂ ≤ n →
      (boundaryIntersectionPoint a b k₂).1 < (boundaryIntersectionPoint a b k₁).1) ∧
    (∃ cstar ∈ Ioo (-b) (boundaryIntersectionPoint a b n).1,
      inTreCurve a b cstar (π / 2)) ∧
    (∃ c_int ε_int, c_int ∈ Ioo (-b) (boundaryIntersectionPoint a b n).1 ∧
      inTreCurve a b c_int ε_int ∧ inBoundaryS b c_int ε_int) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hden_n1 : 0 < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hI_n1 : geometricConstI a b < 2 / (2 * ((n + 1 : ℕ) : ℝ) - 1) := by
    push_cast; convert hI using 2; ring
  have hI_k : ∀ k ≤ n + 1, 1 ≤ k → geometricConstI a b < 2 / (2 * (k : ℝ) - 1) := by
    intro k hk_le hk1
    rcases eq_or_lt_of_le hk_le with rfl | hlt
    · exact hI_n1
    · have hden_k : 0 < 2 * (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk1
        linarith
      have hden_lt : 2 * (k : ℝ) - 1 < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by
        have : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.2 hlt
        linarith
      exact hI_n1.trans (div_lt_div_of_pos_left zero_lt_two hden_k hden_lt)
  refine ⟨fun k hk ↦
      boundaryIntersectionPoint_spec ha hb0 hb1 hk.1 (hI_k k (hk.2.trans (Nat.le_succ n)) hk.1),
    fun k₁ k₂ hk₁ hlt hk₂ ↦
      boundaryIntersectionPoint_fst_strictAnti ha hb0 hb1 hk₁ hlt (hI_k k₂ (by omega) (by omega)),
    ?_, ?_⟩
  · have hI_1n : geometricConstI a b < 1 / (n : ℝ) := by
      refine hI.trans ?_
      rw [div_lt_div_iff₀ (by linarith) hn_pos]
      linarith
    obtain ⟨cstar, hcstar_mem, htre_star⟩ :=
      exists_half_pi_crossing_between ha hb0 hb1 hn hI_1n
    rw [ite_eq_left hI] at hcstar_mem
    have hspec_n1 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := n + 1) (by omega) hI_n1
    exact ⟨cstar, ⟨hspec_n1.1.1.trans hcstar_mem.1, hcstar_mem.2⟩, htre_star⟩
  · have hspec_n1 := boundaryIntersectionPoint_spec ha hb0 hb1 (k := n + 1) (by omega) hI_n1
    have hlt := boundaryIntersectionPoint_fst_strictAnti ha hb0 hb1 (k₁ := n) (k₂ := n + 1)
      hn (Nat.lt_succ_self n) hI_n1
    exact ⟨(boundaryIntersectionPoint a b (n + 1)).1, (boundaryIntersectionPoint a b (n + 1)).2,
      ⟨hspec_n1.1.1, hlt⟩, hspec_n1.2.1, hspec_n1.2.2⟩


end Papers.arxiv_2302_01758
