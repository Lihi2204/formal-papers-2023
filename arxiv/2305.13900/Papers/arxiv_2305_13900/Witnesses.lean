module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13900.EccentricOrdinary
public import Papers.arxiv_2305_13900.EccentricTrig
public import Papers.arxiv_2305_13900.OptimalBounds
public import Papers.arxiv_2305_13900.PlanarTwoEllipses
public import Papers.arxiv_2305_13900.TrueAnomTrig

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Non-Degenerate Joint Witnesses for `arxiv-2305.13900`

Verifies joint satisfiability of all major hypothesis bundles across Sections 2–7 of Gronchi, Baù,
and Grassi (`arXiv:2305.13900v2`) on concrete, non-degenerate, intended-domain Keplerian and
confocal planar configurations under standard Lean axioms:

1. **Non-circular, non-coplanar 3D elliptic pair (`witnessOrbit1`, `witnessOrbit2`)**: shared
   pericenter critical point at `(0, 0)`, root soundness for `sylvesterShat`, `sylvesterThat`,
   `eccUnivPolyU`, and `trueUnivPolyV`, exact degree `16` and nonzero Chebyshev leading coefficient
   yielding a real eigenvalue and eigenvector of `SpectralChebyshev.colleagueMatrixReal 16`, plus
   the Weierstrass and `10 × 10` sampling checks.
2. **Certified `TauCeti.IsMorse` instance (`morseOrbit1`, `morseOrbit2`)**: orthogonal
   non-intersecting circles on `AnomalyTorus` satisfying `TauCeti.IsMorse`, instantiating
   `morse_check_torusEccDistSq` unconditionally (`N = 2(M + m)`, `1 ≤ m`, `1 ≤ M`, `4 ≤ N`).
3. **Optimal Section 6.1 reliability bounds (`gvWitnessOrbit`, `gnWitnessOrbit1`,
   `gnWitnessOrbit2`)**: joint inhabitation of `keplerDmin_circular_le_gvOptimalBound`,
   `keplerDmin_coplanar_circular_eq_sub`, `gvRootXi_counterexample`, and
   `keplerDmin_le_gnMaxDeltaNodBound_of_mutualNodes` alongside
   `sSup_deltaNod_gnSetCPrime_eq_gnMaxDeltaNodBound`.
4. **Planar Section 7 bounds and conjecture witnesses**: coplanar circle-ellipse `≤ 6` bound,
   repaired parallel-tangent counterexample, unconditional `≤ 12` and `10`-critical-point lower
   bound on `(tenCritOrbit1, tenCritOrbit2)`, exact conditional `= 10` under
   `ConfocalEllipsesTenCriticalPointsConjecture`, and `(table2PlanarOrbit1, table2PlanarOrbit2)`.

## Main declarations

* `Papers.arxiv_2305_13900.witnessOrbit1`, `Papers.arxiv_2305_13900.witnessOrbit2`
* `Papers.arxiv_2305_13900.witnessOrbits_nondegenerate`
* `Papers.arxiv_2305_13900.witnessOrbits_ecc_and_true_criticalPoint_zero`
* `Papers.arxiv_2305_13900.witnessOrbits_colleagueMatrixReal_eigenvalue`
* `Papers.arxiv_2305_13900.witnessOrbits_weierstrass_and_grid_check`
* `Papers.arxiv_2305_13900.morseOrbit1`, `Papers.arxiv_2305_13900.morseOrbit2`
* `Papers.arxiv_2305_13900.isMorse_torusEccDistSq_morseOrbits`
* `Papers.arxiv_2305_13900.morseOrbits_morse_check`
* `Papers.arxiv_2305_13900.gvWitnessOrbit`, `Papers.arxiv_2305_13900.gvWitness_joint`
* `Papers.arxiv_2305_13900.gnWitnessOrbit1`, `Papers.arxiv_2305_13900.gnWitnessOrbit2`,
  `Papers.arxiv_2305_13900.gnWitness_joint`
* `Papers.arxiv_2305_13900.planar_witnesses_joint`

## Source correspondence

* `kepdist_new.tex`, Sections 2–7 and Appendices A–C.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open PaperLib Real Polynomial Set
open scoped Matrix Topology ContDiff
open EuclideanGeometry (ConfocalPlanarConic ConfocalEllipsesTenCriticalPointsConjecture)

/-! ### 1. Non-Circular, Non-Coplanar 3D Elliptic Pair and Spectral Chebyshev Witness -/

/-- First witness orbit: non-circular (`e₁ = 1 / 2`), inclined (`i₁ = π / 6`), non-zero node
(`Ω₁ = π / 4`), pericenter along the ascending node (`ω₁ = 0`). -/
def witnessOrbit1 : KeplerOrbit := ⟨2, 1 / 2, Real.pi / 6, Real.pi / 4, 0⟩

theorem witnessOrbit1_def :
    witnessOrbit1 = ⟨2, 1 / 2, Real.pi / 6, Real.pi / 4, 0⟩ := by rfl

/-- Second witness orbit: non-circular (`e₂ = 1 / 3`), inclined (`i₂ = π / 3`), shared node
(`Ω₂ = π / 4`), pericenter along the ascending node (`ω₂ = 0`). -/
def witnessOrbit2 : KeplerOrbit := ⟨3, 1 / 3, Real.pi / 3, Real.pi / 4, 0⟩

theorem witnessOrbit2_def :
    witnessOrbit2 = ⟨3, 1 / 3, Real.pi / 3, Real.pi / 4, 0⟩ := by rfl

private lemma witnessOrbits_coeff_eq :
    coeffK witnessOrbit1 witnessOrbit2 = 1 ∧
      coeffL witnessOrbit1 witnessOrbit2 = 0 ∧
      coeffM witnessOrbit1 witnessOrbit2 = 0 ∧
      coeffN witnessOrbit1 witnessOrbit2 = Real.sqrt 3 / 2 := by
  have hK : coeffK witnessOrbit1 witnessOrbit2 = 1 := by
    rw [coeffK_def, mathcalP_def, mathfrakP_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, perifocalP_zero, perifocalP_one, perifocalP_two,
      witnessOrbit1_def, witnessOrbit2_def, Real.cos_zero, Real.sin_zero, mul_zero, one_mul]
    linear_combination Real.cos_sq_add_sin_sq (Real.pi / 4)
  have hL : coeffL witnessOrbit1 witnessOrbit2 = 0 := by
    rw [coeffL_def, mathcalQ_def, mathfrakP_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, perifocalQ_zero, perifocalQ_one, perifocalQ_two,
      perifocalP_zero, perifocalP_one, perifocalP_two, witnessOrbit1_def, witnessOrbit2_def,
      Real.cos_zero, Real.sin_zero]
    ring
  have hM : coeffM witnessOrbit1 witnessOrbit2 = 0 := by
    rw [coeffM_def, mathcalP_def, mathfrakQ_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, perifocalP_zero, perifocalP_one, perifocalP_two,
      perifocalQ_zero, perifocalQ_one, perifocalQ_two, witnessOrbit1_def, witnessOrbit2_def,
      Real.cos_zero, Real.sin_zero]
    ring
  have hN : coeffN witnessOrbit1 witnessOrbit2 = Real.sqrt 3 / 2 := by
    rw [coeffN_def, mathcalQ_def, mathfrakQ_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, perifocalQ_zero, perifocalQ_one, perifocalQ_two,
      witnessOrbit1_def, witnessOrbit2_def, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul,
      zero_sub, zero_add, one_mul]
    have hc4 : Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi / 4)
    have h1 : Real.cos (Real.pi / 6) * Real.cos (Real.pi / 3) +
        Real.sin (Real.pi / 6) * Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_six, Real.sin_pi_div_three]
      ring
    linear_combination Real.cos (Real.pi / 6) * Real.cos (Real.pi / 3) * hc4 + h1
  exact ⟨hK, hL, hM, hN⟩

/-- Non-degeneracy, non-circularity, non-coplanarity, and perifocal inner products of
`(witnessOrbit1, witnessOrbit2)`. -/
theorem witnessOrbits_nondegenerate :
    witnessOrbit1.IsElliptic ∧ 0 < witnessOrbit1.e ∧
      witnessOrbit2.IsElliptic ∧ 0 < witnessOrbit2.e ∧
      witnessOrbit1.toConic.IsValid ∧ witnessOrbit2.toConic.IsValid ∧
      witnessOrbit1.incl ≠ witnessOrbit2.incl ∧
      coeffK witnessOrbit1 witnessOrbit2 = 1 ∧
      coeffL witnessOrbit1 witnessOrbit2 = 0 ∧
      coeffM witnessOrbit1 witnessOrbit2 = 0 ∧
      coeffN witnessOrbit1 witnessOrbit2 = Real.sqrt 3 / 2 := by
  have h1 : witnessOrbit1.IsElliptic := by
    rw [KeplerOrbit.isElliptic_iff, witnessOrbit1_def]; norm_num
  have h2 : witnessOrbit2.IsElliptic := by
    rw [KeplerOrbit.isElliptic_iff, witnessOrbit2_def]; norm_num
  have hne : witnessOrbit1.incl ≠ witnessOrbit2.incl := by
    rw [witnessOrbit1_def, witnessOrbit2_def]; dsimp only; linarith [Real.pi_pos]
  exact ⟨h1, by rw [witnessOrbit1_def]; norm_num, h2, by rw [witnessOrbit2_def]; norm_num,
    h1.toConic_isValid, h2.toConic_isValid, hne, witnessOrbits_coeff_eq⟩

private lemma witnessOrbits_hasDerivAt_ecc_zero :
    HasDerivAt (fun x ↦ eccDistSq witnessOrbit1 witnessOrbit2 x 0) 0 0 ∧
      HasDerivAt (fun y ↦ eccDistSq witnessOrbit1 witnessOrbit2 0 y) 0 0 := by
  obtain ⟨_, hL, hM, _⟩ := witnessOrbits_coeff_eq
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_eccDistSq_left witnessOrbit1 witnessOrbit2 0 0).congr_deriv ?_
    simp [eccY_def, Real.sin_zero, hL]
  · refine (hasDerivAt_eccDistSq_right witnessOrbit1 witnessOrbit2 0 0).congr_deriv ?_
    simp [eccY_def, Real.sin_zero, hM]

/-- Joint verification of the eccentric-anomaly, shifted, trigonometric, and true-anomaly methods
on `(witnessOrbit1, witnessOrbit2)` at the pericenter critical point `(0, 0)`. -/
theorem witnessOrbits_ecc_and_true_criticalPoint_zero :
    IsEccCriticalPoint witnessOrbit1 witnessOrbit2 0 0 ∧
      (sylvesterShat witnessOrbit1 witnessOrbit2).det.eval 0 = 0 ∧
      (sylvesterShat witnessOrbit1 witnessOrbit2).det.natDegree ≤ 16 ∧
      (sylvesterThat witnessOrbit1 witnessOrbit2 (Real.pi / 3)).det.eval
        (Real.tan (-(Real.pi / 3) / 2)) = 0 ∧
      (sylvesterThat witnessOrbit1 witnessOrbit2 (Real.pi / 3)).det.natDegree ≤ 16 ∧
      (eccUnivPolyU witnessOrbit1 witnessOrbit2).IsRoot 1 ∧
      (eccUnivPolyU witnessOrbit1 witnessOrbit2).natDegree ≤ 16 ∧
      trueCritPts witnessOrbit1.toConic witnessOrbit2.toConic 0 0 ∧
      (trueUnivPolyV witnessOrbit1.toConic witnessOrbit2.toConic).IsRoot 1 ∧
      (trueUnivPolyV witnessOrbit1.toConic witnessOrbit2.toConic).natDegree ≤ 16 ∧
      trueShiftedCritPts witnessOrbit1.toConic witnessOrbit2.toConic 0 0 (Real.pi / 3) := by
  obtain ⟨_, hL, hM, _⟩ := witnessOrbits_coeff_eq
  obtain ⟨hd1, hd2⟩ := witnessOrbits_hasDerivAt_ecc_zero
  have hcrit_ecc : IsEccCriticalPoint witnessOrbit1 witnessOrbit2 0 0 := by
    rw [isEccCriticalPoint_iff, hd1.deriv, hd2.deriv]; exact ⟨rfl, rfl⟩
  have hS0 : (sylvesterShat witnessOrbit1 witnessOrbit2).det.eval 0 = 0 := by
    have ht := eval_det_sylvesterShat_tan_half_eq_zero_of_isEccCriticalPoint
      (o₁ := witnessOrbit1) (o₂ := witnessOrbit2) (by rw [witnessOrbit1_def]; norm_num)
      (by rw [witnessOrbit2_def]; norm_num) (by simp; norm_num) (by simp; norm_num) hcrit_ecc
    simpa using ht
  have hT0 : (sylvesterThat witnessOrbit1 witnessOrbit2 (Real.pi / 3)).det.eval
      (Real.tan (-(Real.pi / 3) / 2)) = 0 := by
    have hcos : Real.cos (0 - Real.pi / 3) ≠ -1 := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]; norm_num
    have ht := eval_det_sylvesterThat_tan_half_eq_zero_of_isEccCriticalPoint
      (o₁ := witnessOrbit1) (o₂ := witnessOrbit2) (by rw [witnessOrbit1_def]; norm_num)
      (by rw [witnessOrbit2_def]; norm_num) hcos (by simp; norm_num) hcrit_ecc
    simpa only [zero_sub] using ht
  have hu : (eccUnivPolyU witnessOrbit1 witnessOrbit2).IsRoot 1 := by
    have hr := (abs_cos_le_one_and_eccUnivPolyU_isRoot_of_hasDerivAt_eccDistSq
      (by rw [witnessOrbit1_def]; norm_num) (by rw [witnessOrbit2_def]; norm_num)
      (by rw [witnessOrbit1_def]; norm_num) (by rw [witnessOrbit2_def]; norm_num) hd1 hd2).2
    rwa [Real.cos_zero] at hr
  have htd1 : HasDerivAt
      (fun x ↦ trueDistSq witnessOrbit1.toConic witnessOrbit2.toConic x 0) 0 0 := by
    refine (hasDerivAt_trueDistSq_left (o₁ := witnessOrbit1.toConic)
      (o₂ := witnessOrbit2.toConic) (by simp [witnessOrbit1_def]; norm_num)).congr_deriv ?_
    simp [trueY_def, Real.sin_zero, toConic_coeffL, hL]
  have htd2 : HasDerivAt
      (fun y ↦ trueDistSq witnessOrbit1.toConic witnessOrbit2.toConic 0 y) 0 0 := by
    refine (hasDerivAt_trueDistSq_right (o₁ := witnessOrbit1.toConic)
      (o₂ := witnessOrbit2.toConic) (by simp [witnessOrbit2_def]; norm_num)).congr_deriv ?_
    simp [trueY_def, Real.sin_zero, toConic_coeffM, hM]
  have hp1 : witnessOrbit1.toConic.param ≠ 0 := by
    rw [KeplerOrbit.toConic_param, KeplerOrbit.param_def, witnessOrbit1_def]; norm_num
  have hp2 : witnessOrbit2.toConic.param ≠ 0 := by
    rw [KeplerOrbit.toConic_param, KeplerOrbit.param_def, witnessOrbit2_def]; norm_num
  have hf1 : 1 + witnessOrbit1.toConic.e * Real.cos 0 ≠ 0 := by
    simp [witnessOrbit1_def]; norm_num
  have hf2 : 1 + witnessOrbit2.toConic.e * Real.cos 0 ≠ 0 := by
    simp [witnessOrbit2_def]; norm_num
  have hcrit_true : trueCritPts witnessOrbit1.toConic witnessOrbit2.toConic 0 0 :=
    (deriv_trueDistSq_eq_zero_iff_trueCritPts hp1 hp2 hf1 hf2).mp ⟨htd1.deriv, htd2.deriv⟩
  have hv : (trueUnivPolyV witnessOrbit1.toConic witnessOrbit2.toConic).IsRoot 1 := by
    simpa [Real.cos_zero] using isRoot_trueUnivPolyV_of_trueCritPts hcrit_true hf2
  exact ⟨hcrit_ecc, hS0, natDegree_det_sylvesterShat_le _ _, hT0,
    natDegree_det_sylvesterThat_le _ _ _, hu, natDegree_eccUnivPolyU_le _ _, hcrit_true, hv,
    natDegree_trueUnivPolyV_le _ _, (trueShiftedCritPts_iff_trueCritPts _ _ 0 0 _).mpr hcrit_true⟩

private lemma coeff_add_mul_sq_sixteen {p q : ℝ[X]} (hp : p.natDegree ≤ 7)
    (hq : q.natDegree ≤ 8) :
    (p ^ 2 * (X ^ 2 - 1) + q ^ 2).coeff 16 = p.coeff 7 ^ 2 + q.coeff 8 ^ 2 := by
  have hp2_deg : (p ^ 2).natDegree ≤ 14 := Polynomial.natDegree_pow_le.trans (by omega)
  have hp2_16 : (p ^ 2).coeff 16 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hp2_14 : (p ^ 2).coeff 14 = p.coeff 7 ^ 2 := by
    rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (7, 7)]
    · ring
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : 7 < a
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt ha), zero_mul]
      · have hb : 7 < b := by
          by_contra hnb
          exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hb), mul_zero]
    · simp
  have hq2_16 : (q ^ 2).coeff 16 = q.coeff 8 ^ 2 := by
    rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (8, 8)]
    · ring
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : 8 < a
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt ha), zero_mul]
      · have hb : 8 < b := by
          by_contra hnb
          exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hb), mul_zero]
    · simp
  rw [Polynomial.coeff_add, mul_sub, mul_one, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X_pow, hp2_16, sub_zero, hp2_14, hq2_16]

private lemma eccBivarPolyG_witnessOrbits_eq :
    eccBivarPolyG witnessOrbit1 witnessOrbit2 =
      C (C (2 : ℝ) * X ^ 2) * X ^ 6 +
        C (C (1513 / 324 : ℝ) * X ^ 4 - C (253 / 9 : ℝ) * X ^ 2) * X ^ 4 +
        C (C (2 : ℝ) * X ^ 6 - C (289 / 18 : ℝ) * X ^ 4 + C (2 : ℝ) * X ^ 2) * X ^ 2 := by
  let rP : ℝ → (ℝ[X])[X] := fun c ↦ C (C c)
  let xP : (ℝ[X])[X] := C X
  let yP : (ℝ[X])[X] := X
  obtain ⟨hK, hL, hM, hN⟩ := witnessOrbits_coeff_eq
  set b : ℝ := 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
    Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) * (Real.sqrt 3 / 2)
  set m : ℝ := 3 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
    Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) * (Real.sqrt 3 / 2)
  have hb_sq : b ^ 2 = 2 := by
    have h1 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) ^ 2 = 8 / 9 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hb2 : b ^ 2 = 4 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 *
        Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (Real.sqrt 3 ^ 2 / 4) := by dsimp only [b]; ring
    rw [hb2, h1, h2, h3]; norm_num
  have hm_eq : m = 3 / 2 * b := by dsimp only [b, m]; ring
  have hrP_mul (u v : ℝ) : rP u * rP v = rP (u * v) := by simp [rP]
  have hrP_pow (u : ℝ) (k : ℕ) : rP u ^ k = rP (u ^ k) := by simp [rP]
  have hrP_b2 : rP b ^ 2 = rP 2 := by rw [hrP_pow, hb_sq]
  have hrP_b4 : rP b ^ 4 = rP 4 := by
    calc rP b ^ 4 = (rP b ^ 2) ^ 2 := by ring
      _ = rP 4 := by rw [hrP_b2, hrP_pow]; norm_num
  have hrP_b6 : rP b ^ 6 = rP 8 := by
    calc rP b ^ 6 = (rP b ^ 2) ^ 3 := by ring
      _ = rP 8 := by rw [hrP_b2, hrP_pow]; norm_num
  rw [eccBivarPolyG_def]; dsimp only
  rw [hK, hL, hM, hN, witnessOrbit1_def, witnessOrbit2_def]; dsimp only
  have h01 : (2 : ℝ) * (1 / 2) * 1 - 3 * (1 / 3) = 0 := by norm_num
  have h02 : (3 : ℝ) * (1 / 3) * 1 - 2 * (1 / 2) = 0 := by norm_num
  have hα : C (C ((2 : ℝ) * Real.sqrt (1 - (1 / 3) ^ 2) * 0) * X) - C (C ((2 : ℝ) * 1)) * X =
      -(rP 2 * yP) := by simp [rP, yP]
  have hβ : C (C ((2 : ℝ) * Real.sqrt (1 - (1 / 2) ^ 2) *
        Real.sqrt (1 - (1 / 3) ^ 2) * (Real.sqrt 3 / 2)) * X) -
      C (C ((2 : ℝ) * Real.sqrt (1 - (1 / 2) ^ 2) * 0)) * X = rP b * xP := by
    simp [rP, xP, b]
  have hγ : C (C ((3 : ℝ) * (1 / 3) ^ 2) * X) * X -
        C (C ((2 : ℝ) * (1 / 2) * Real.sqrt (1 - (1 / 3) ^ 2) * 0) * X) +
      C (C ((2 : ℝ) * (1 / 2) * 1 - 3 * (1 / 3))) * X = rP (1 / 3) * xP * yP := by
    simp only [mul_zero, zero_mul, Polynomial.C_0, sub_zero, h01, add_zero]
    norm_num [rP, xP, yP, mul_assoc]
  have hlam : C (C ((2 : ℝ) * (1 / 2) ^ 2)) = rP (1 / 2) := by norm_num [rP]
  have hμ : C (C ((3 : ℝ) * Real.sqrt (1 - (1 / 2) ^ 2) *
        Real.sqrt (1 - (1 / 3) ^ 2) * (Real.sqrt 3 / 2))) * X +
      C (C ((3 : ℝ) * Real.sqrt (1 - (1 / 2) ^ 2) * 0) * X) -
      C (C ((3 : ℝ) * Real.sqrt (1 - (1 / 2) ^ 2) * (1 / 3) * 0)) =
      rP (3 / 2) * rP b * yP := by
    simp only [mul_zero, zero_mul, Polynomial.C_0, add_zero, sub_zero]
    calc C (C m) * X = rP m * yP := rfl
      _ = rP (3 / 2 * b) * yP := by rw [hm_eq]
      _ = rP (3 / 2) * rP b * yP := by rw [hrP_mul]
  have hν : C (C ((3 : ℝ) * (1 / 3) * 1 - 2 * (1 / 2))) -
        C (C ((3 : ℝ) * Real.sqrt (1 - (1 / 3) ^ 2) * 0)) * X -
      C (C ((3 : ℝ) * 1) * X) = -(rP 3 * xP) := by
    simp only [Polynomial.C_0, mul_zero, zero_mul, sub_zero, mul_one]
    simp [rP, xP]
  rw [hα, hβ, hγ, hlam, hμ, hν, eccTrigPolyG_def]
  trans
    (rP (3 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2 * rP b ^ 2) * xP ^ 2 * yP ^ 6 +
      ((rP (1 / 3) ^ 4 * rP (1 / 2) ^ 2 -
          2 * rP (3 / 2) * rP (1 / 2) * rP (1 / 3) ^ 3 * rP b ^ 2 -
          2 * rP (1 / 2) * rP 3 * rP (1 / 3) ^ 3 * rP 2 +
          rP (3 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP b ^ 4 +
          rP 3 ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2) * xP ^ 4 +
        (-rP 2 ^ 4 * rP 3 ^ 2 + 2 * rP (3 / 2) * rP 3 * rP 2 ^ 3 * rP b ^ 2 +
          2 * rP (1 / 2) * rP 3 * rP (1 / 3) * rP 2 ^ 3 -
          rP (1 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2 -
          rP (3 / 2) ^ 2 * rP 2 ^ 2 * rP b ^ 4) * xP ^ 2) * yP ^ 4 +
      (rP 3 ^ 2 * rP (1 / 3) ^ 2 * rP b ^ 2 * xP ^ 6 +
        (-rP (3 / 2) ^ 2 * rP b ^ 6 +
          2 * rP (3 / 2) * rP (1 / 2) * rP (1 / 3) * rP b ^ 4 +
          2 * rP (3 / 2) * rP 3 * rP 2 * rP b ^ 4 -
          rP (1 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP b ^ 2 -
          rP 3 ^ 2 * rP 2 ^ 2 * rP b ^ 2) * xP ^ 4 +
        (rP (1 / 2) ^ 2 * rP 2 ^ 2 * rP b ^ 2) * xP ^ 2) * yP ^ 2
  · ring
  rw [hrP_b6, hrP_b4, hrP_b2]
  have c_y6 : rP (3 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2 * rP 2 = rP 2 := by
    simp only [rP, ← map_pow, ← map_mul]; norm_num
  have c_x4y4 : rP (1 / 3) ^ 4 * rP (1 / 2) ^ 2 -
      2 * rP (3 / 2) * rP (1 / 2) * rP (1 / 3) ^ 3 * rP 2 -
      2 * rP (1 / 2) * rP 3 * rP (1 / 3) ^ 3 * rP 2 +
      rP (3 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 4 +
      rP 3 ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2 = rP (1513 / 324) := by
    have htwo : (2 : (ℝ[X])[X]) = rP 2 := rfl
    rw [htwo]; simp only [rP, ← map_pow, ← map_mul, ← map_add, ← map_sub]; norm_num
  have c_x2y4 : -rP 2 ^ 4 * rP 3 ^ 2 + 2 * rP (3 / 2) * rP 3 * rP 2 ^ 3 * rP 2 +
      2 * rP (1 / 2) * rP 3 * rP (1 / 3) * rP 2 ^ 3 -
      rP (1 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 2 ^ 2 -
      rP (3 / 2) ^ 2 * rP 2 ^ 2 * rP 4 = -rP (253 / 9) := by
    have htwo : (2 : (ℝ[X])[X]) = rP 2 := rfl
    rw [htwo]; simp only [rP, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← map_neg]; norm_num
  have c_x6y2 : rP 3 ^ 2 * rP (1 / 3) ^ 2 * rP 2 = rP 2 := by
    simp only [rP, ← map_pow, ← map_mul]; norm_num
  have c_x4y2 : -rP (3 / 2) ^ 2 * rP 8 +
      2 * rP (3 / 2) * rP (1 / 2) * rP (1 / 3) * rP 4 +
      2 * rP (3 / 2) * rP 3 * rP 2 * rP 4 -
      rP (1 / 2) ^ 2 * rP (1 / 3) ^ 2 * rP 2 -
      rP 3 ^ 2 * rP 2 ^ 2 * rP 2 = -rP (289 / 18) := by
    have htwo : (2 : (ℝ[X])[X]) = rP 2 := rfl
    rw [htwo]; simp only [rP, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← map_neg]; norm_num
  have c_x2y2 : rP (1 / 2) ^ 2 * rP 2 ^ 2 * rP 2 = rP 2 := by
    simp only [rP, ← map_pow, ← map_mul]; norm_num
  rw [c_y6, c_x4y4, c_x2y4, c_x6y2, c_x4y2, c_x2y2]
  simp only [rP, xP, yP, map_add, map_sub, map_mul, map_pow]
  ring

private lemma eccUnivPolyU_witnessOrbits_coeff_sixteen_pos :
    0 < (eccUnivPolyU witnessOrbit1 witnessOrbit2).coeff 16 := by
  have heq := eccBivarPolyG_witnessOrbits_eq
  have hg0 : eccBivarGCoeff0 witnessOrbit1 witnessOrbit2 = 0 := by
    rw [eccBivarGCoeff0_def, heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hg2 : eccBivarGCoeff2 witnessOrbit1 witnessOrbit2 =
      C (2 : ℝ) * X ^ 6 - C (289 / 18 : ℝ) * X ^ 4 + C (2 : ℝ) * X ^ 2 := by
    rw [eccBivarGCoeff2_def, heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hg4 : eccBivarGCoeff4 witnessOrbit1 witnessOrbit2 =
      C (1513 / 324 : ℝ) * X ^ 4 - C (253 / 9 : ℝ) * X ^ 2 := by
    rw [eccBivarGCoeff4_def, heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hg6 : eccBivarGCoeff6 witnessOrbit1 witnessOrbit2 = C (2 : ℝ) * X ^ 2 := by
    rw [eccBivarGCoeff6_def, heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have h1m2 : ((1 - X ^ 2 : ℝ[X]) ^ 2) = 1 - 2 * X ^ 2 + X ^ 4 := by ring
  have h1m3 : ((1 - X ^ 2 : ℝ[X]) ^ 3) = 1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6 := by ring
  have hcoeff1 (p : ℝ[X]) : ((1 - X ^ 2) * p).coeff 8 = p.coeff 8 - p.coeff 6 := by
    rw [sub_mul, one_mul, mul_comm (X ^ 2), Polynomial.coeff_sub]
    have h6 : (p * X ^ 2).coeff 8 = p.coeff 6 := Polynomial.coeff_mul_X_pow p 2 6
    rw [h6]
  have hcoeff2 (p : ℝ[X]) :
      ((1 - X ^ 2) ^ 2 * p).coeff 8 = p.coeff 8 - 2 * p.coeff 6 + p.coeff 4 := by
    rw [h1m2, add_mul, sub_mul, one_mul, mul_assoc (2 : ℝ[X]), mul_comm (X ^ 2),
      mul_comm (X ^ 4)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul]
    rw [Polynomial.coeff_mul_X_pow p 2 6, Polynomial.coeff_mul_X_pow p 4 4]
  have hcoeff3 (p : ℝ[X]) :
      ((1 - X ^ 2) ^ 3 * p).coeff 8 =
        p.coeff 8 - 3 * p.coeff 6 + 3 * p.coeff 4 - p.coeff 2 := by
    rw [h1m3, sub_mul, add_mul, sub_mul, one_mul, mul_assoc (3 : ℝ[X]), mul_assoc (3 : ℝ[X]),
      mul_comm (X ^ 2), mul_comm (X ^ 4), mul_comm (X ^ 6)]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul]
    rw [Polynomial.coeff_mul_X_pow p 2 6, Polynomial.coeff_mul_X_pow p 4 4,
      Polynomial.coeff_mul_X_pow p 6 2]
  have hb8 : (eccRedB witnessOrbit1 witnessOrbit2).coeff 8 = 217 / 324 := by
    rw [eccRedB_def, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, hg0,
      Polynomial.coeff_zero, zero_add, hcoeff1, hcoeff2, hcoeff3, hg2, hg4, hg6]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [eccUnivPolyU_def, coeff_add_mul_sq_sixteen (natDegree_eccRedA_le _ _)
    (natDegree_eccRedB_le _ _), hb8]
  positivity

/-- Spectral Chebyshev colleague-matrix witness on `(witnessOrbit1, witnessOrbit2)`: `eccUnivPolyU`
has exact degree `16`, nonzero degree-16 Chebyshev coefficient, and realizes `cos 0 = 1` in the
real spectrum and eigenspace of `SpectralChebyshev.colleagueMatrixReal 16`. -/
theorem witnessOrbits_colleagueMatrixReal_eigenvalue :
    (eccUnivPolyU witnessOrbit1 witnessOrbit2).natDegree = 16 ∧
      eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16 ⟨16, Nat.lt_succ_self 16⟩ ≠ 0 ∧
      (1 : ℝ) ∈ spectrum ℝ (SpectralChebyshev.colleagueMatrixReal 16
        (eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16)) ∧
      ∃ v : Fin 16 → ℝ, v ≠ 0 ∧
        SpectralChebyshev.colleagueMatrixReal 16
          (eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16) *ᵥ v = (1 : ℝ) • v := by
  have hc16_pos := eccUnivPolyU_witnessOrbits_coeff_sixteen_pos
  have hdeg_le := natDegree_eccUnivPolyU_le witnessOrbit1 witnessOrbit2
  have hdeg : (eccUnivPolyU witnessOrbit1 witnessOrbit2).natDegree = 16 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hc16_pos.ne')
  have hc_ne : eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16 ⟨16, Nat.lt_succ_self 16⟩ ≠
      0 := by
    intro h0
    have hexp := congrArg (Polynomial.lcoeff ℝ 16) (eccUnivPolyU_eq_sum_chebyshevT hdeg_le)
    rw [map_sum] at hexp
    have hsum0 : (∑ j : Fin 17, Polynomial.lcoeff ℝ 16
        (C (eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16 j) *
          Polynomial.Chebyshev.T ℝ (j : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change (C (eccUnivChebyshevCoeff witnessOrbit1 witnessOrbit2 16 j) *
        Polynomial.Chebyshev.T ℝ (j : ℕ)).coeff 16 = 0
      rw [Polynomial.coeff_C_mul]
      rcases eq_or_ne j ⟨16, Nat.lt_succ_self 16⟩ with rfl | hj
      · rw [h0, zero_mul]
      · have hj_lt : (j : ℕ) < 16 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          (fun h ↦ hj (Fin.ext h))
        have hT0 : (Polynomial.Chebyshev.T ℝ (j : ℕ)).coeff 16 = 0 := by
          refine Polynomial.coeff_eq_zero_of_degree_lt ?_
          exact lt_of_le_of_lt (Polynomial.Chebyshev.degree_T_le _)
            (WithBot.coe_lt_coe.mpr hj_lt)
        rw [hT0, mul_zero]
    change (eccUnivPolyU witnessOrbit1 witnessOrbit2).coeff 16 = _ at hexp
    rw [hsum0] at hexp
    linarith [hc16_pos]
  obtain ⟨hd1, hd2⟩ := witnessOrbits_hasDerivAt_ecc_zero
  obtain ⟨_, hspec, heig⟩ := cos_mem_spectrum_and_isEigenvalue_of_hasDerivAt_eccDistSq
    (by rw [witnessOrbit1_def]; norm_num) (by rw [witnessOrbit2_def]; norm_num)
    (by rw [witnessOrbit1_def]; norm_num) (by rw [witnessOrbit2_def]; norm_num)
    hd1 hd2 (by norm_num : 2 ≤ 16) hdeg_le hc_ne
  rw [Real.cos_zero] at hspec heig
  exact ⟨hdeg, hc_ne, hspec, heig⟩

/-- Weierstrass check (W) and `10 × 10` uniform sampling bound on `(witnessOrbit1, witnessOrbit2)`,
together with the explicit pericenter upper bound `keplerDmin ≤ 1`. -/
theorem witnessOrbits_weierstrass_and_grid_check :
    (∃ pMin pMax : ℝ × ℝ,
      IsEccCriticalPoint witnessOrbit1 witnessOrbit2 pMin.1 pMin.2 ∧
      IsEccCriticalPoint witnessOrbit1 witnessOrbit2 pMax.1 pMax.2 ∧
      eccDist witnessOrbit1 witnessOrbit2 pMin.1 pMin.2 = keplerDmin witnessOrbit1 witnessOrbit2 ∧
      eccDist witnessOrbit1 witnessOrbit2 pMax.1 pMax.2 = keplerDmax witnessOrbit1 witnessOrbit2) ∧
      keplerDmin witnessOrbit1 witnessOrbit2 ≤ uniformSampleGridMin witnessOrbit1 witnessOrbit2 10 ∧
      keplerDmin witnessOrbit1 witnessOrbit2 ≤ 1 := by
  have hd0 : eccDist witnessOrbit1 witnessOrbit2 0 0 = 1 := by
    obtain ⟨hK, _, _, _⟩ := witnessOrbits_coeff_eq
    rw [eccDist_eq_sqrt_eccDistSq, eccDistSq_expand, eccX_def, eccX_def, eccY_def, eccY_def, hK]
    simp only [Real.cos_zero, Real.sin_zero, witnessOrbit1_def, witnessOrbit2_def]
    norm_num
  exact ⟨weierstrass_check_eccCriticalPoint witnessOrbit1 witnessOrbit2,
    keplerDmin_le_uniformSampleGridMin_ten witnessOrbit1 witnessOrbit2,
    hd0 ▸ keplerDmin_le_eccDist witnessOrbit1 witnessOrbit2 0 0⟩

/-! ### 2. Certified `TauCeti.IsMorse` Instance for the Morse Check (M) -/

/-- First orthogonal circular orbit of radius `1` in the `xy`-plane. -/
def morseOrbit1 : KeplerOrbit := ⟨1, 0, 0, 0, 0⟩

theorem morseOrbit1_def : morseOrbit1 = ⟨1, 0, 0, 0, 0⟩ := by rfl

/-- Second orthogonal circular orbit of radius `2` in the `xz`-plane (`i₂ = π / 2`). -/
def morseOrbit2 : KeplerOrbit := ⟨2, 0, Real.pi / 2, 0, 0⟩

theorem morseOrbit2_def : morseOrbit2 = ⟨2, 0, Real.pi / 2, 0, 0⟩ := by rfl

private lemma eccDistSq_morseOrbits (u₁ u₂ : ℝ) :
    eccDistSq morseOrbit1 morseOrbit2 u₁ u₂ = 5 - 4 * Real.cos u₁ * Real.cos u₂ := by
  have hK : coeffK morseOrbit1 morseOrbit2 = 1 := by
    rw [coeffK_def, mathcalP_def, mathfrakP_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [morseOrbit1_def, morseOrbit2_def]
  have hL : coeffL morseOrbit1 morseOrbit2 = 0 := by
    rw [coeffL_def, mathcalQ_def, mathfrakP_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [morseOrbit1_def, morseOrbit2_def]
  have hM : coeffM morseOrbit1 morseOrbit2 = 0 := by
    rw [coeffM_def, mathcalP_def, mathfrakQ_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [morseOrbit1_def, morseOrbit2_def]
  have hN : coeffN morseOrbit1 morseOrbit2 = 0 := by
    rw [coeffN_def, mathcalQ_def, mathfrakQ_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [morseOrbit1_def, morseOrbit2_def]
  rw [eccDistSq_expand, hK, hL, hM, hN, eccX_def, eccX_def, eccY_def, eccY_def,
    morseOrbit1_def, morseOrbit2_def]
  dsimp only; simp only [sub_zero, one_mul, mul_one, Real.sqrt_one, zero_pow two_ne_zero]
  linear_combination Real.cos_sq_add_sin_sq u₁ + 4 * Real.cos_sq_add_sin_sq u₂

/-- Certified `TauCeti.IsMorse` instance: the squared Keplerian distance between the orthogonal
non-intersecting circular orbits `morseOrbit1` and `morseOrbit2` is a smooth Morse function on
`AnomalyTorus`. -/
theorem isMorse_torusEccDistSq_morseOrbits :
    TauCeti.IsMorse torusModel (torusEccDistSq morseOrbit1 morseOrbit2) := by
  rw [TauCeti.isMorse_iff]
  refine ⟨contMDiff_torusEccDistSq morseOrbit1 morseOrbit2, fun x hf0 ↦ ?_⟩
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦ 5 - 4 * Real.cos (z 0) * Real.cos (z 1)
  have hev : torusEccDistSq morseOrbit1 morseOrbit2 ∘ (extChartAt torusModel x).symm
      =ᶠ[𝓝 (extChartAt torusModel x x)] g := by
    refine (torusEccDistSq_comp_extChartAt_symm_eventuallyEq morseOrbit1 morseOrbit2 x).trans ?_
    exact Filter.Eventually.of_forall fun z ↦ eccDistSq_morseOrbits (z 0) (z 1)
  refine TauCeti.IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ hev.symm
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  set y := extChartAt torusModel x x
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let Df : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun z ↦
    (4 * Real.sin (z 0) * Real.cos (z 1)) • p0 + (4 * Real.cos (z 0) * Real.sin (z 1)) • p1
  have hDf : ∀ z : Fin 2 → ℝ, HasFDerivAt g (Df z) z := fun z ↦ by
    have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.cos (w 0))
        ((-Real.sin (z 0)) • p0) z :=
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).cos
    have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.cos (w 1))
        ((-Real.sin (z 1)) • p1) z :=
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).cos
    have hmul : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 4 * Real.cos (w 0) * Real.cos (w 1))
        ((-4 * Real.sin (z 0) * Real.cos (z 1)) • p0 +
          (-4 * Real.cos (z 0) * Real.sin (z 1)) • p1) z :=
      ((h0.const_mul 4).mul h1).congr_fderiv (by ext w; simp [p0, p1]; ring)
    exact (hmul.const_sub 5).congr_fderiv (by ext w; simp [Df, p0, p1]; ring)
  have hf_eq : fderiv ℝ g = Df := funext fun z ↦ (hDf z).fderiv
  have hDfy0 : Df y = 0 := by rw [← hf_eq, ← hev.fderiv_eq]; exact hf0
  have heq0 : Real.sin (y 0) * Real.cos (y 1) = 0 := by
    have h := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![1, 0]) hDfy0
    simp only [Df, add_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      p0, p1] at h
    linarith
  have heq1 : Real.cos (y 0) * Real.sin (y 1) = 0 := by
    have h := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![0, 1]) hDfy0
    simp only [Df, add_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add,
      p0, p1] at h
    linarith
  let c0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (4 * Real.cos (y 0) * Real.cos (y 1)) • p0 + (-4 * Real.sin (y 0) * Real.sin (y 1)) • p1
  let c1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-4 * Real.sin (y 0) * Real.sin (y 1)) • p0 + (4 * Real.cos (y 0) * Real.cos (y 1)) • p1
  have hc0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 4 * Real.sin (z 0) * Real.cos (z 1)) c0 y := by
    have hs0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.sin (w 0)) (Real.cos (y 0) • p0) y :=
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).sin
    have hc1' : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.cos (w 1))
        ((-Real.sin (y 1)) • p1) y :=
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).cos
    exact ((hs0.const_mul 4).mul hc1').congr_fderiv (by ext w; simp [c0, p0, p1]; ring)
  have hc1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 4 * Real.cos (z 0) * Real.sin (z 1)) c1 y := by
    have hc0' : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.cos (w 0))
        ((-Real.sin (y 0)) • p0) y :=
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).cos
    have hs1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.sin (w 1)) (Real.cos (y 1) • p1) y :=
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).sin
    exact ((hc0'.const_mul 4).mul hs1).congr_fderiv (by ext w; simp [c1, p0, p1]; ring)
  have hH : HasFDerivAt (fderiv ℝ g) (c0.smulRight p0 + c1.smulRight p1) y := by
    rw [hf_eq]; exact (hc0.smul_const p0).add (hc1.smul_const p1)
  have hcont : ContDiffAt ℝ 2 g y :=
    ((show ContDiff ℝ ∞ g by fun_prop).of_le (by simp)).contDiffAt
  refine ⟨hcont, by rw [hf_eq]; exact hDfy0, fun v hv ↦ ?_⟩
  have hv' : ∀ w : Fin 2 → ℝ, (c0.smulRight p0 + c1.smulRight p1) v w = 0 := by
    intro w
    have := hv w
    simpa [ContinuousLinearMap.toBilinForm_apply, hH.fderiv] using this
  have hv0 : 4 * Real.cos (y 0) * Real.cos (y 1) * v 0 -
      4 * Real.sin (y 0) * Real.sin (y 1) * v 1 = 0 := by
    have h := hv' ![1, 0]
    simp only [c0, c1, p0, p1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one, mul_zero, add_zero] at h
    linarith
  have hv1 : -4 * Real.sin (y 0) * Real.sin (y 1) * v 0 +
      4 * Real.cos (y 0) * Real.cos (y 1) * v 1 = 0 := by
    have h := hv' ![0, 1]
    simp only [c0, c1, p0, p1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_zero, mul_one, zero_add] at h
    linarith
  have hdiag_case (h0 : Real.sin (y 0) = 0) (h1 : Real.sin (y 1) = 0) : v = 0 := by
    have hc0_sq : Real.cos (y 0) ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq (y 0); rw [h0] at hsq; linarith
    have hc1_sq : Real.cos (y 1) ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq (y 1); rw [h1] at hsq; linarith
    have hk_ne : 4 * Real.cos (y 0) * Real.cos (y 1) ≠ 0 := by
      intro hkz
      have hsq : (4 * Real.cos (y 0) * Real.cos (y 1)) ^ 2 = 16 := by nlinarith [hc0_sq, hc1_sq]
      rw [hkz] at hsq; norm_num at hsq
    rw [h0, h1] at hv0 hv1
    have hw0 : (4 * Real.cos (y 0) * Real.cos (y 1)) * v 0 = 0 := by linarith
    have hw1 : (4 * Real.cos (y 0) * Real.cos (y 1)) * v 1 = 0 := by linarith
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hw0).resolve_left hk_ne
    · exact (mul_eq_zero.mp hw1).resolve_left hk_ne
  rcases mul_eq_zero.mp heq0 with hs0 | hc1z
  · have hc0_sq : Real.cos (y 0) ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq (y 0); rw [hs0] at hsq; linarith
    have hc0_ne : Real.cos (y 0) ≠ 0 := fun h ↦ by rw [h] at hc0_sq; norm_num at hc0_sq
    exact hdiag_case hs0 ((mul_eq_zero.mp heq1).resolve_left hc0_ne)
  · have hs1_sq : Real.sin (y 1) ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq (y 1); rw [hc1z] at hsq; linarith
    have hs1_ne : Real.sin (y 1) ≠ 0 := fun h ↦ by rw [h] at hs1_sq; norm_num at hs1_sq
    have hc0z : Real.cos (y 0) = 0 := (mul_eq_zero.mp heq1).resolve_right hs1_ne
    have hs0_sq : Real.sin (y 0) ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq (y 0); rw [hc0z] at hsq; linarith
    have hs_ne : -4 * Real.sin (y 0) * Real.sin (y 1) ≠ 0 := by
      intro hsz
      have hsq : (-4 * Real.sin (y 0) * Real.sin (y 1)) ^ 2 = 16 := by nlinarith [hs0_sq, hs1_sq]
      rw [hsz] at hsq; norm_num at hsq
    rw [hc0z, hc1z] at hv0 hv1
    have hw0 : (-4 * Real.sin (y 0) * Real.sin (y 1)) * v 0 = 0 := by linarith
    have hw1 : (-4 * Real.sin (y 0) * Real.sin (y 1)) * v 1 = 0 := by linarith
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hw0).resolve_left hs_ne
    · exact (mul_eq_zero.mp hw1).resolve_left hs_ne

/-- Unconditional Morse check (M) witness: on `(morseOrbit1, morseOrbit2)`, `N = 2(M + m)`,
`1 ≤ m`, `1 ≤ M`, and `4 ≤ N`. -/
theorem morseOrbits_morse_check :
    (TauCeti.totalCriticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2)).toNat =
      2 * ((TauCeti.criticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2) 2).toNat +
        (TauCeti.criticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2) 0).toNat) ∧
      1 ≤ (TauCeti.criticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2) 0).toNat ∧
      1 ≤ (TauCeti.criticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2) 2).toNat ∧
      4 ≤ (TauCeti.totalCriticalCount torusModel (torusEccDistSq morseOrbit1 morseOrbit2)).toNat :=
  morse_check_torusEccDistSq morseOrbit1 morseOrbit2 isMorse_torusEccDistSq_morseOrbits

/-! ### 3. Section 6.1 Optimal Bound Witnesses (Gronchi–Valsecchi and Gronchi–Niederman) -/

/-- Non-circular, non-coplanar orbit `⟨2, 1/2, π/3, π/4, π/6⟩` satisfying `ω ∈ [0, π / 2]`. -/
def gvWitnessOrbit : KeplerOrbit := ⟨2, 1 / 2, Real.pi / 3, Real.pi / 4, Real.pi / 6⟩

theorem gvWitnessOrbit_def :
    gvWitnessOrbit = ⟨2, 1 / 2, Real.pi / 3, Real.pi / 4, Real.pi / 6⟩ := by rfl

/-- Joint Section 6.1 Gronchi–Valsecchi witness: circular-orbit MOID bound, coplanar attainment,
and the `(1 / 2, 5, arcsin (4 / 5))` parabolic-cubic counterexample. -/
theorem gvWitness_joint :
    gvWitnessOrbit.IsElliptic ∧ 0 < gvWitnessOrbit.e ∧
      gvWitnessOrbit.argPeri ∈ Icc 0 (Real.pi / 2) ∧ (0 : ℝ) < 3 / 2 ∧
      keplerDmin gvWitnessOrbit ⟨3 / 2, 0, 0, 0, 0⟩ ≤
        gvOptimalBound gvWitnessOrbit.periapsis (3 / 2) gvWitnessOrbit.argPeri ∧
      keplerDmin ⟨1, 0, 0, 0, Real.pi / 6⟩ ⟨3 / 2, 0, 0, 0, 0⟩ = 3 / 2 - 1 ∧
      gvRootXi (1 / 2) 5 (Real.arcsin (4 / 5)) = 1 ∧
      (gvCubicPaperTypo (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 ≠ 0 := by
  have ho : gvWitnessOrbit.IsElliptic := by
    rw [KeplerOrbit.isElliptic_iff, gvWitnessOrbit_def]; norm_num
  have hom : gvWitnessOrbit.argPeri ∈ Icc 0 (Real.pi / 2) := by
    rw [gvWitnessOrbit_def]; dsimp only; constructor <;> linarith [Real.pi_pos]
  obtain ⟨_, _, hxi, _, _⟩ := gvRootXi_counterexample
  obtain ⟨_, hty, _, _⟩ := gvCubicPaperTypo_counterexample
  exact ⟨ho, by rw [gvWitnessOrbit_def]; norm_num, hom, by norm_num,
    keplerDmin_circular_le_gvOptimalBound ho hom (by norm_num),
    keplerDmin_coplanar_circular_eq_sub (by norm_num) (by norm_num) (Real.pi / 6), hxi, hty⟩

/-- First non-circular 3D orbit `⟨2, 1/2, π/3, 0, -π/4⟩` for the Gronchi–Niederman witness. -/
def gnWitnessOrbit1 : KeplerOrbit := ⟨2, 1 / 2, Real.pi / 3, 0, -Real.pi / 4⟩

theorem gnWitnessOrbit1_def :
    gnWitnessOrbit1 = ⟨2, 1 / 2, Real.pi / 3, 0, -Real.pi / 4⟩ := by rfl

/-- Second non-circular 3D orbit `⟨3, 1/3, π/4, 0, -π/6⟩` for the Gronchi–Niederman witness. -/
def gnWitnessOrbit2 : KeplerOrbit := ⟨3, 1 / 3, Real.pi / 4, 0, -Real.pi / 6⟩

theorem gnWitnessOrbit2_def :
    gnWitnessOrbit2 = ⟨3, 1 / 3, Real.pi / 4, 0, -Real.pi / 6⟩ := by rfl

/-- Joint Section 6.1 Gronchi–Niederman witness: two non-circular, non-coplanar elliptic orbits
with shared ascending node `(ωMut₁, ωMut₂) = (π / 4, π / 6)`, `ωMut₁ ∈ (0, π / 2]`, and the
sharp upper bound `keplerDmin ≤ gnMaxDeltaNodBound = sSup deltaNod '' C'`. -/
theorem gnWitness_joint :
    gnWitnessOrbit1.IsElliptic ∧ 0 < gnWitnessOrbit1.e ∧
      gnWitnessOrbit2.IsElliptic ∧ 0 < gnWitnessOrbit2.e ∧
      gnWitnessOrbit1.incl ≠ gnWitnessOrbit2.incl ∧
      (Real.pi / 4) ∈ Ioc 0 (Real.pi / 2) ∧
      keplerDmin gnWitnessOrbit1 gnWitnessOrbit2 ≤
        gnMaxDeltaNodBound gnWitnessOrbit2 gnWitnessOrbit1.periapsis (Real.pi / 4) ∧
      sSup ((fun p : ℝ × ℝ ↦ deltaNod gnWitnessOrbit1.periapsis p.1 (Real.pi / 4)
        gnWitnessOrbit2.periapsis gnWitnessOrbit2.e p.2) '' gnSetCPrime) =
        gnMaxDeltaNodBound gnWitnessOrbit2 gnWitnessOrbit1.periapsis (Real.pi / 4) := by
  have ho1 : gnWitnessOrbit1.IsElliptic := by
    rw [KeplerOrbit.isElliptic_iff, gnWitnessOrbit1_def]; norm_num
  have ho2 : gnWitnessOrbit2.IsElliptic := by
    rw [KeplerOrbit.isElliptic_iff, gnWitnessOrbit2_def]; norm_num
  have hne : gnWitnessOrbit1.incl ≠ gnWitnessOrbit2.incl := by
    rw [gnWitnessOrbit1_def, gnWitnessOrbit2_def]; dsimp only; linarith [Real.pi_pos]
  have hom : (Real.pi / 4) ∈ Ioc 0 (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hnode : Real.cos (Real.pi / 4) • mathcalP gnWitnessOrbit1 +
      Real.sin (Real.pi / 4) • mathcalQ gnWitnessOrbit1 =
      Real.cos (Real.pi / 6) • mathfrakP gnWitnessOrbit2 +
      Real.sin (Real.pi / 6) • mathfrakQ gnWitnessOrbit2 := by
    have hn4 : -Real.pi / 4 = -(Real.pi / 4) := by ring
    have hn6 : -Real.pi / 6 = -(Real.pi / 6) := by ring
    ext j
    simp only [mathcalP_def, mathcalQ_def, mathfrakP_def, mathfrakQ_def, gnWitnessOrbit1_def,
      gnWitnessOrbit2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hn4, hn6]
    fin_cases j
    · simp only [Fin.zero_eta, perifocalP_zero, perifocalQ_zero, Real.cos_zero, Real.sin_zero,
        Real.cos_neg, Real.sin_neg]
      linear_combination Real.cos_sq_add_sin_sq (Real.pi / 4) -
        Real.cos_sq_add_sin_sq (Real.pi / 6)
    · simp only [Fin.mk_one, perifocalP_one, perifocalQ_one, Real.cos_zero, Real.sin_zero,
        Real.cos_neg, Real.sin_neg]
      ring
    · simp only [Fin.reduceFinMk, perifocalP_two, perifocalQ_two, Real.cos_neg, Real.sin_neg]
      ring
  have hq1 : 0 < gnWitnessOrbit1.periapsis := by
    rw [KeplerOrbit.periapsis_def, gnWitnessOrbit1_def]; norm_num
  exact ⟨ho1, by rw [gnWitnessOrbit1_def]; norm_num, ho2, by rw [gnWitnessOrbit2_def]; norm_num,
    hne, hom, keplerDmin_le_gnMaxDeltaNodBound_of_mutualNodes ho1 ho2 hom hnode,
    sSup_deltaNod_gnSetCPrime_eq_gnMaxDeltaNodBound ho2 hq1 hom⟩

/-! ### 4. Section 7 Planar Witnesses (Circular-Elliptic, Two-Ellipses, and Conjecture) -/

/-- Joint Section 7 planar witnesses: sharp `≤ 6` bound for circle + ellipse, parallel-tangent
counterexample, unconditional `10 ≤ ncard ≤ 12` on `(tenCritOrbit1, tenCritOrbit2)`, Table 2
configuration bound `≤ 12`, and exact conditional `ncard = 10` under
`ConfocalEllipsesTenCriticalPointsConjecture`. -/
theorem planar_witnesses_joint :
    (let e₁ : ConfocalPlanarConic := ⟨1, 1 / 2, Real.pi / 6⟩
     let c₂ : ConfocalPlanarConic := ⟨2, 0, 0⟩
     e₁.IsNonCircularElliptic ∧ c₂.IsCircular ∧
       (ConfocalPlanarConic.torusCriticalPoints e₁ c₂).Finite ∧
       (ConfocalPlanarConic.torusCriticalPoints e₁ c₂).ncard ≤ 6) ∧
      (∃ c₁ c₂ : ConfocalPlanarConic, ∃ f₁ f₂ : ℝ, c₁.IsElliptic ∧ c₂.IsCircular ∧
        ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ ≠ 0 ∧
        AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) ∧
        ¬ ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂) ∧
      ((ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).Finite ∧
        10 ≤ (ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).ncard ∧
        (ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).ncard ≤ 12) ∧
      ((ConfocalPlanarConic.torusCriticalPoints table2PlanarOrbit1 table2PlanarOrbit2).Finite ∧
        (ConfocalPlanarConic.torusCriticalPoints table2PlanarOrbit1 table2PlanarOrbit2).ncard ≤
          12) ∧
      (ConfocalEllipsesTenCriticalPointsConjecture →
        (ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).ncard = 10) := by
  have he1 : (⟨1, 1 / 2, Real.pi / 6⟩ : ConfocalPlanarConic).IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff]; norm_num
  have hc2 : (⟨2, 0, 0⟩ : ConfocalPlanarConic).IsCircular := by
    rw [ConfocalPlanarConic.isCircular_iff]; norm_num
  obtain ⟨hfin6, hcard6⟩ := card_planar_circular_elliptic_criticalPoints_le_six he1 hc2
  obtain ⟨hc1p, hc2p, _, hdp, hparp, _, hncritp⟩ := planar_parallel_not_critical_counterexample
  have ht1 : tenCritOrbit1.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, tenCritOrbit1_def]; norm_num
  have ht2 : tenCritOrbit2.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, tenCritOrbit2_def]; norm_num
  have htne : tenCritOrbit1.param ≠ tenCritOrbit2.param ∨
      tenCritOrbit1.eccVec ≠ tenCritOrbit2.eccVec :=
    Or.inl (by simp [ConfocalPlanarConic.param_def, tenCritOrbit1_def, tenCritOrbit2_def]; norm_num)
  obtain ⟨hfin12, hcard12⟩ := card_planar_two_ellipses_criticalPoints_le_twelve ht1 ht2 htne
  have h10 := ten_le_ncard_torusCriticalPoints_tenCritOrbits
  have htb1 : table2PlanarOrbit1.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, table2PlanarOrbit1_def]; norm_num
  have htb2 : table2PlanarOrbit2.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, table2PlanarOrbit2_def]; norm_num
  have htbne : table2PlanarOrbit1.param ≠ table2PlanarOrbit2.param ∨
      table2PlanarOrbit1.eccVec ≠ table2PlanarOrbit2.eccVec :=
    Or.inl (by
      simp [ConfocalPlanarConic.param_def, table2PlanarOrbit1_def, table2PlanarOrbit2_def]
      norm_num)
  refine ⟨⟨he1, hc2, hfin6, hcard6⟩,
    ⟨⟨4 / 7, 3 / 4, 0⟩, ⟨1, 0, 0⟩, Real.pi / 2, Real.arcsin (4 / 5), hc1p, hc2p,
      by rw [hdp]; norm_num, hparp, hncritp⟩,
    ⟨hfin12, h10, hcard12⟩,
    card_planar_two_ellipses_criticalPoints_le_twelve htb1 htb2 htbne,
    fun hconj ↦ le_antisymm
      (card_planar_two_ellipses_criticalPoints_le_ten_of_conjecture hconj ht1 ht2 htne).2 h10⟩

end Papers.arxiv_2305_13900
