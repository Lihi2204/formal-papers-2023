module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13722.SchurWallBase

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Szegő Entropy Monotonicity and Blaschke L² Poisson Bounds

Formalization of the Szegő entropy inequality for Geronimus Schur-wall perturbations, the
harmonic-logarithmic Poisson identity for outer-normalized reflected polynomials, and the Blaschke
L² Poisson bound from Roman Bessonov, *On rate of convergence for universality limits*
(`arXiv:2306.13722v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.szegoEntropy_perturbedWallMeasure_le`: Szegő relative entropy
  monotonicity `szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n λ)) λ ≤
  szegoEntropy μ λ`.
* `Papers.arxiv_2306_13722.exists_perturbedWallParam_szegoEntropy_le`: existence of a Schur-wall
  perturbation decreasing Szegő entropy at `λ`.
* `Papers.arxiv_2306_13722.integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel`:
  exact L² Poisson identity for `φ̃_n^*(λ) / φ̃_n^* - 1`.
* `Papers.arxiv_2306_13722.perturbedBlaschke`, `Papers.arxiv_2306_13722.perturbedPhase`,
  `Papers.arxiv_2306_13722.integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel`:
  Blaschke L² Poisson bound in terms of `exp (szegoEntropy ν λ) - 1`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Lemma 1 (`\label{l4}`, `\eqref{eq3}`) and Lemma 2 (`\label{l5}`, `\eqref{eq5}` Schur-wall &
  moment setup): imported from `Papers.arxiv_2306_13722.SchurWallBase`.
* Lemma 2 (`\label{l5}`, Szegő entropy bound): `szegoEntropy_perturbedWallMeasure_le`,
  `exists_perturbedWallParam_szegoEntropy_le`.
* Lemma 3 (`\label{l6}`, `\eqref{eq17}`):
  `integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel`.
* Lemma 5: `perturbedBlaschke`, `perturbedPhase`,
  `integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped ComplexOrder ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z (mem_univ z))

private lemma circle_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (ξ : Circle) :
    (ξ : ℂ) - z ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hz

private lemma continuous_poissonKernel_circle {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) := by
  have hfun : (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) =
      fun ξ : Circle ↦ (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam)).re :=
    funext fun ξ ↦ Complex.poissonKernel_circle_eq_re_herglotz lam ξ
  rw [hfun]
  exact Complex.continuous_re.comp ((continuous_circle_coe.add continuous_const).div
    (continuous_circle_coe.sub continuous_const)
    (circle_sub_ne_zero (mem_ball_zero_iff.mpr hlam)))

private lemma integral_norm_sq_perturbedPhiStar_mul_poissonKernel {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ∫ ξ : Circle,
        ‖(opucPerturbedPhiStar μ n (perturbedWallParam μ n lam)).eval (ξ : ℂ)‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) ∂μ = 1 := by
  let a := perturbedWallParam μ n lam
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  let ν := perturbedWallMeasure μ n a
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_perturbedWallMeasure hsupp hn ha
  let P := opucPerturbedPhiStar μ n a
  let Q₀ := opucPerturbedPhi μ n a
  have hν_int : ∫ ξ : Circle, ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) ∂ν = 1 := by
    rw [integral_perturbedWallMeasure hsupp hn ha (fun ζ ↦ ‖P.eval ζ‖ ^ 2 * poissonKernel 0 lam ζ)]
    have hcongr : Set.EqOn
        (fun ζ : ℂ ↦ (‖P.eval ζ‖ ^ 2)⁻¹ • (‖P.eval ζ‖ ^ 2 * poissonKernel 0 lam ζ))
        (poissonKernel 0 lam) (sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hne : ‖P.eval ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hζ.le))
      dsimp only
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [Real.circleAverage_congr_sphere hcongr]
    simpa using TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (w := lam)
      (by simpa [mem_ball_zero_iff] using hlam)
  rcases eq_or_ne lam 0 with rfl | hlam0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    subst hm
    have ha0 : a = -starRingEnd ℂ (verblunskyAlpha μ (m + 1)) := by
      dsimp [a]
      rw [perturbedWallParam_def, Nat.succ_sub_one, schurAlpha_zero_eq hsupp m]
      have hβ0 : schurBeta μ m 0 ≠ 0 :=
        (schurBeta_ne_zero_and_norm_schurAlpha_lt hsupp m 0 (mem_ball_self zero_lt_one)).1
      exact mul_div_cancel_right₀ _ hβ0
    have hP_eq : P = opucOrthonormalPhiStar μ (m + 1) := by
      change opucPerturbedPhiStar μ (m + 1) a = opucOrthonormalPhiStar μ (m + 1)
      rw [ha0]
      exact Polynomial.opucPerturbedPhiStar_eq_opucOrthonormalPhiStar hsupp m
    have hP_ker : (fun ξ : Circle ↦ ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 0 (ξ : ℂ)) =
        fun ξ : Circle ↦ ‖(opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ)‖ ^ 2 := by
      ext ξ
      simp [hP_eq, poissonKernel_def]
    rw [hP_ker]
    have hinner := Polynomial.circlePolyInner_opucOrthonormalPhiStar_self hsupp (m + 1)
    have hre := congrArg Complex.re hinner
    have hint : Integrable (fun ξ : Circle ↦
        (opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ) *
          starRingEnd ℂ ((opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ))) μ :=
      integrable_mul_star_eval_circle μ _ _
    rw [circlePolyInner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
    simp only [Complex.reCLM_apply] at hre
    have hfun : (fun ξ : Circle ↦
        ((opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ) *
          starRingEnd ℂ ((opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ))).re) =
        fun ξ : Circle ↦ ‖(opucOrthonormalPhiStar μ (m + 1)).eval (ξ : ℂ)‖ ^ 2 := by
      ext ξ
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hfun, Complex.one_re] at hre
    exact hre
  · have hP_deg : P.degree ≤ (n : WithBot ℕ) := Polynomial.degree_opucPerturbedPhiStar_le μ n a
    have hQ₀_deg : Q₀.degree ≤ (n : WithBot ℕ) := Polynomial.degree_opucPerturbedPhi_le μ n a
    have hP_star : P = circleStar n Q₀ := Polynomial.opucPerturbedPhiStar_eq_circleStar μ n a
    have hQ₀_star : Q₀ = circleStar n P := by
      rw [hP_star, Polynomial.circleStar_circleStar hQ₀_deg]
    let R : ℂ[X] := P * Q₀
    let r₂ : ℂ := (starRingEnd ℂ lam)⁻¹
    have hconj_ne : starRingEnd ℂ lam ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hlam0
    have hr₂_ne : r₂ ≠ 0 := inv_ne_zero hconj_ne
    have hr₂_diff : r₂ - lam ≠ 0 := by
      intro h0
      have heq : r₂ = lam := sub_eq_zero.mp h0
      have hnorm : ‖r₂‖ = ‖lam‖ := congrArg norm heq
      rw [norm_inv, Complex.norm_conj] at hnorm
      have : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlam
      linarith
    let u₁ : ℂ := R.eval lam / lam ^ n
    let A : ℂ := (u₁.re : ℂ)
    let B : ℂ := ((u₁.im / (1 - ‖lam‖ ^ 2)) : ℝ) * Complex.I
    have h1mlam_pos : 0 < 1 - ‖lam‖ ^ 2 := by
      have : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam (norm_nonneg _) (by norm_num)
      linarith
    have hP_r₂ : P.eval r₂ = r₂ ^ n * starRingEnd ℂ (Q₀.eval lam) := by
      rw [hP_star, Polynomial.eval_circleStar_eq_pow_mul_conj_eval n hQ₀_deg hr₂_ne]
      have hinv : (starRingEnd ℂ r₂)⁻¹ = lam := by dsimp [r₂]; simp
      rw [hinv]
    have hQ₀_r₂ : Q₀.eval r₂ = r₂ ^ n * starRingEnd ℂ (P.eval lam) := by
      rw [hQ₀_star, Polynomial.eval_circleStar_eq_pow_mul_conj_eval n hP_deg hr₂_ne]
      have hinv : (starRingEnd ℂ r₂)⁻¹ = lam := by dsimp [r₂]; simp
      rw [hinv]
    have hR_r₂ : R.eval r₂ = r₂ ^ n * starRingEnd ℂ u₁ := by
      have h_pow : (starRingEnd ℂ lam ^ n)⁻¹ = r₂ ^ n := by dsimp [r₂]; rw [inv_pow]
      dsimp [R, u₁]
      rw [eval_mul, hP_r₂, hQ₀_r₂, map_div₀, map_pow, div_eq_mul_inv, h_pow]
      simp only [map_mul, eval_mul]
      ring
    let T : ℂ[X] := R - C A * X ^ n - C B * X ^ (n - 1) * (C lam - C (starRingEnd ℂ lam) * X ^ 2)
    have hT_lam : T.eval lam = 0 := by
      have hlamp_ne : lam ^ n ≠ 0 := pow_ne_zero n hlam0
      have hpow_split : lam ^ (n - 1) * lam = lam ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have h_AB : A + B * (1 - ‖lam‖ ^ 2) = u₁ := by
        dsimp [A, B]
        calc
          (u₁.re : ℂ) + (u₁.im / (1 - ‖lam‖ ^ 2) : ℝ) * Complex.I * (1 - ‖lam‖ ^ 2)
              = (u₁.re : ℂ) +
                  (((u₁.im / (1 - ‖lam‖ ^ 2) * (1 - ‖lam‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
          _ = (u₁.re : ℂ) + (u₁.im : ℂ) * Complex.I := by
                rw [div_mul_cancel₀ _ h1mlam_pos.ne']
          _ = u₁ := Complex.re_add_im u₁
      have hconj_mul : lam * starRingEnd ℂ lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp [T]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      calc
        R.eval lam - A * lam ^ n - B * lam ^ (n - 1) * (lam - starRingEnd ℂ lam * lam ^ 2)
            = u₁ * lam ^ n - A * lam ^ n -
                B * (lam ^ (n - 1) * lam) * (1 - lam * starRingEnd ℂ lam) := by
              rw [div_mul_cancel₀ _ hlamp_ne]; ring
        _ = (u₁ - (A + B * (1 - ‖lam‖ ^ 2))) * lam ^ n := by
              rw [hpow_split, hconj_mul]; push_cast; ring
        _ = 0 := by rw [h_AB, sub_self, zero_mul]
    have hT_r₂ : T.eval r₂ = 0 := by
      have h_AB : A - B * (1 - ‖lam‖ ^ 2) = starRingEnd ℂ u₁ := by
        dsimp [A, B]
        calc
          (u₁.re : ℂ) - (u₁.im / (1 - ‖lam‖ ^ 2) : ℝ) * Complex.I * (1 - ‖lam‖ ^ 2)
              = (u₁.re : ℂ) -
                  (((u₁.im / (1 - ‖lam‖ ^ 2) * (1 - ‖lam‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
          _ = (u₁.re : ℂ) - (u₁.im : ℂ) * Complex.I := by
                rw [div_mul_cancel₀ _ h1mlam_pos.ne']
          _ = starRingEnd ℂ u₁ := by apply Complex.ext <;> simp
      have hfac : r₂ ^ (n - 1) * (lam - starRingEnd ℂ lam * r₂ ^ 2) =
          -r₂ ^ n * (1 - ‖lam‖ ^ 2) := by
        have hpow_split : r₂ ^ (n - 1) * r₂ = r₂ ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        have h1 : starRingEnd ℂ lam * r₂ = 1 := by dsimp [r₂]; exact mul_inv_cancel₀ hconj_ne
        have h2 : lam * starRingEnd ℂ lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          r₂ ^ (n - 1) * (lam - starRingEnd ℂ lam * r₂ ^ 2)
              = r₂ ^ (n - 1) * lam - (r₂ ^ (n - 1) * r₂) * (starRingEnd ℂ lam * r₂) := by ring
          _ = r₂ ^ (n - 1) * lam * (starRingEnd ℂ lam * r₂) - r₂ ^ n := by
                rw [h1, mul_one, hpow_split]; ring
          _ = (r₂ ^ (n - 1) * r₂) * (lam * starRingEnd ℂ lam) - r₂ ^ n := by ring
          _ = r₂ ^ n * ((‖lam‖ ^ 2 : ℝ) : ℂ) - r₂ ^ n := by rw [hpow_split, h2]
          _ = -r₂ ^ n * (1 - ‖lam‖ ^ 2) := by push_cast; ring
      dsimp [T]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      rw [hR_r₂, mul_assoc B, hfac]
      calc
        r₂ ^ n * starRingEnd ℂ u₁ - A * r₂ ^ n - B * (-r₂ ^ n * (1 - ‖lam‖ ^ 2))
            = (starRingEnd ℂ u₁ - (A - B * (1 - ‖lam‖ ^ 2))) * r₂ ^ n := by ring
        _ = 0 := by rw [h_AB, sub_self, zero_mul]
    obtain ⟨T₁, hT₁⟩ := dvd_iff_isRoot.mpr hT_lam
    have hT₁_r₂ : T₁.eval r₂ = 0 := by
      have h := congrArg (eval r₂) hT₁
      rw [hT_r₂, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hr₂_diff
    obtain ⟨T₂, hT₂⟩ := dvd_iff_isRoot.mpr hT₁_r₂
    let D : ℂ[X] := C (-(starRingEnd ℂ lam)⁻¹) * T₂
    let q₂ : ℂ[X] := (X - C lam) * (1 - C (starRingEnd ℂ lam) * X)
    have hT_fac : T = q₂ * D := by
      have hlin : 1 - C (starRingEnd ℂ lam) * X =
          C (-starRingEnd ℂ lam) * (X - C r₂) := by
        have h1 : C (-starRingEnd ℂ lam) * C (-r₂) = 1 := by
          rw [← map_mul, neg_mul_neg, show starRingEnd ℂ lam * r₂ = 1 from mul_inv_cancel₀ hconj_ne,
            map_one]
        calc
          1 - C (starRingEnd ℂ lam) * X
              = C (-starRingEnd ℂ lam) * X + C (-starRingEnd ℂ lam) * C (-r₂) := by
                rw [h1]; simp only [map_neg]; ring
          _ = C (-starRingEnd ℂ lam) * (X - C r₂) := by
                simp only [map_neg, sub_eq_add_neg]; ring
      have hCD : C (-starRingEnd ℂ lam) * D = T₂ := by
        dsimp [D]
        rw [← mul_assoc, ← map_mul, neg_mul_neg, mul_inv_cancel₀ hconj_ne, map_one, one_mul]
      calc
        T = (X - C lam) * ((X - C r₂) * T₂) := by rw [hT₁, hT₂]
        _ = (X - C lam) * ((X - C r₂) * (C (-starRingEnd ℂ lam) * D)) := by rw [hCD]
        _ = ((X - C lam) * (C (-starRingEnd ℂ lam) * (X - C r₂))) * D := by ring
        _ = q₂ * D := by rw [← hlin]
    have hT_deg : T.degree ≤ ((2 * n : ℕ) : WithBot ℕ) := by
      have hR_deg : R.degree ≤ ((2 * n : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans (by simpa [two_mul] using add_le_add hP_deg hQ₀_deg)
      have hAn_deg : (C A * X ^ n).degree ≤ ((2 * n : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans (by
          have hle : (0 : WithBot ℕ) + (n : WithBot ℕ) ≤ ((2 * n : ℕ) : WithBot ℕ) := by
            norm_cast; omega
          exact (add_le_add degree_C_le (degree_X_pow n).le).trans hle)
      have hB_deg : (C B * X ^ (n - 1) * (C lam - C (starRingEnd ℂ lam) * X ^ 2)).degree ≤
          ((2 * n : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        have h1 : (C B * X ^ (n - 1)).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
          (degree_mul_le _ _).trans (by
            have hle : (0 : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) ≤
                ((n - 1 : ℕ) : WithBot ℕ) := by norm_cast; omega
            exact (add_le_add degree_C_le (degree_X_pow (n - 1)).le).trans hle)
        have h2 : (C lam - C (starRingEnd ℂ lam) * X ^ 2).degree ≤ (2 : WithBot ℕ) := by
          refine (degree_sub_le _ _).trans (max_le ?_ ?_)
          · exact degree_C_le.trans (by decide)
          · have hle : (0 : WithBot ℕ) + (2 : WithBot ℕ) ≤ (2 : WithBot ℕ) := by decide
            exact (degree_mul_le _ _).trans
              ((add_le_add degree_C_le (degree_X_pow 2).le).trans hle)
        have hle : ((n - 1 : ℕ) : WithBot ℕ) + (2 : WithBot ℕ) ≤ ((2 * n : ℕ) : WithBot ℕ) := by
          norm_cast; omega
        exact (add_le_add h1 h2).trans hle
      exact (degree_sub_le _ _).trans (max_le ((degree_sub_le _ _).trans (max_le hR_deg hAn_deg))
        hB_deg)
    have hD_deg : D.natDegree ≤ 2 * (n - 1) := by
      by_cases hD0 : D = 0
      · simp [hD0]
      · have hq₂_deg1 : (X - C lam).degree = (1 : WithBot ℕ) := degree_X_sub_C lam
        have hq₂_deg2 : (1 - C (starRingEnd ℂ lam) * X).degree = (1 : WithBot ℕ) := by
          have h1 : 1 - C (starRingEnd ℂ lam) * X = C (-starRingEnd ℂ lam) * X + 1 := by
            simp [map_neg]; ring
          have hdeg_lt : (1 : ℂ[X]).degree < (C (-starRingEnd ℂ lam) * X).degree := by
            rw [degree_one, degree_mul, degree_C (neg_ne_zero.mpr hconj_ne), degree_X]
            decide
          rw [h1, degree_add_eq_left_of_degree_lt hdeg_lt, degree_mul,
            degree_C (neg_ne_zero.mpr hconj_ne), degree_X]
          rfl
        have hq₂_ne : q₂ ≠ 0 := by
          refine mul_ne_zero (X_sub_C_ne_zero lam) ?_
          intro h0
          rw [h0, degree_zero] at hq₂_deg2
          exact absurd hq₂_deg2 (by decide)
        have hq₂_deg : q₂.degree = (2 : WithBot ℕ) := by
          dsimp [q₂]
          rw [degree_mul, hq₂_deg1, hq₂_deg2]
          rfl
        have hq₂_nd : q₂.natDegree = 2 := natDegree_eq_of_degree_eq_some hq₂_deg
        have hT_nd : T.natDegree ≤ 2 * n := natDegree_le_of_degree_le hT_deg
        have hmul_nd := natDegree_mul hq₂_ne hD0
        rw [← hT_fac, hq₂_nd] at hmul_nd
        omega
    have hpt : ∀ ξ : Circle,
        ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) : ℝ) : ℂ) =
          (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ) +
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ) := by
      intro ξ
      let z : ℂ := (ξ : ℂ)
      have hz_norm : ‖z‖ = 1 := Circle.norm_coe ξ
      have hz_ne : z ≠ 0 := ξ.coe_ne_zero
      have hz_conj : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
      have hz_den1 : z - lam ≠ 0 := circle_sub_ne_zero (mem_ball_zero_iff.mpr hlam) ξ
      have hz_den2 : 1 - starRingEnd ℂ lam * z ≠ 0 := by
        intro h0
        have hnorm : ‖starRingEnd ℂ lam * z‖ = 1 := by
          have : starRingEnd ℂ lam * z = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one]
        rw [norm_mul, Complex.norm_conj, hz_norm, mul_one] at hnorm
        linarith
      have hz_den2' : 1 - z * starRingEnd ℂ lam ≠ 0 := by rwa [mul_comm]
      have hden_eq : (z - lam) * (1 - starRingEnd ℂ lam * z) = z * (‖z - lam‖ ^ 2 : ℂ) := by
        have hnsq : ((‖z - lam‖ ^ 2 : ℝ) : ℂ) = (z - lam) * starRingEnd ℂ (z - lam) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        rw [← Complex.ofReal_pow]
        rw [hnsq, map_sub]
        calc
          (z - lam) * (1 - starRingEnd ℂ lam * z)
              = (z - lam) * (z * starRingEnd ℂ z - starRingEnd ℂ lam * z) := by rw [hz_conj]
          _ = z * ((z - lam) * (starRingEnd ℂ z - starRingEnd ℂ lam)) := by ring
      have hP_norm_sq : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ z) ^ n * (P.eval z * Q₀.eval z) := by
        have hQ₀_eval : Q₀.eval z = z ^ n * starRingEnd ℂ (P.eval z) :=
          hQ₀_star ▸ Polynomial.eval_circleStar_circle n hP_deg ξ
        have hzn_conj : (starRingEnd ℂ z) ^ n * z ^ n = 1 := by
          rw [← mul_pow, mul_comm, hz_conj, one_pow]
        have hnsq : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * starRingEnd ℂ (P.eval z) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        rw [hQ₀_eval, hnsq]
        calc
          P.eval z * starRingEnd ℂ (P.eval z)
              = ((starRingEnd ℂ z) ^ n * z ^ n) * (P.eval z * starRingEnd ℂ (P.eval z)) := by
                rw [hzn_conj, one_mul]
          _ = (starRingEnd ℂ z) ^ n * (P.eval z * (z ^ n * starRingEnd ℂ (P.eval z))) := by ring
      have hP_ker : ((‖P.eval z‖ ^ 2 * poissonKernel 0 lam z : ℝ) : ℂ) =
          ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - 1) * R.eval z /
            ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by
        have hpois : (poissonKernel 0 lam z : ℂ) =
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * z / ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by
          rw [poissonKernel_def, sub_zero, sub_zero, hz_norm, one_pow, hden_eq]
          push_cast
          have hnorm_ne : ((‖z - lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
            have : ‖z - lam‖ ≠ 0 := norm_ne_zero_iff.mpr hz_den1
            exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 this)
          field_simp [hz_ne, hnorm_ne]
        have hzn1 : (starRingEnd ℂ z) ^ n * z = (starRingEnd ℂ z) ^ (n - 1) := by
          have hn_sub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
          calc
            (starRingEnd ℂ z) ^ n * z
                = (starRingEnd ℂ z) ^ ((n - 1) + 1) * z := by rw [hn_sub]
            _ = (starRingEnd ℂ z) ^ (n - 1) * (starRingEnd ℂ z * z) := by rw [pow_succ]; ring
            _ = (starRingEnd ℂ z) ^ (n - 1) := by rw [mul_comm _ z, hz_conj, mul_one]
        rw [Complex.ofReal_mul, hP_norm_sq, hpois]
        dsimp [R]
        rw [eval_mul]
        calc
          (starRingEnd ℂ z) ^ n * (P.eval z * Q₀.eval z) *
              (((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * z / ((z - lam) * (1 - starRingEnd ℂ lam * z)))
              = ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ n * z) * (P.eval z * Q₀.eval z) /
                  ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by ring
          _ = ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - 1) * (P.eval z * Q₀.eval z) /
                  ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by rw [hzn1]
      have hR_split : R.eval z =
          A * z ^ n + B * z ^ (n - 1) * (lam - starRingEnd ℂ lam * z ^ 2) +
            (z - lam) * (1 - starRingEnd ℂ lam * z) * D.eval z := by
        have hT_eq := congrArg (eval z) hT_fac
        dsimp [T, q₂] at hT_eq
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hT_eq
        linear_combination hT_eq
      have h_herg_im :
          (lam - starRingEnd ℂ lam * z ^ 2) / ((z - lam) * (1 - starRingEnd ℂ lam * z)) =
          Complex.I * ((((z + lam) / (z - lam)).im : ℝ) : ℂ) := by
        have hconj_herg : starRingEnd ℂ ((z + lam) / (z - lam)) =
            (1 + starRingEnd ℂ lam * z) / (1 - starRingEnd ℂ lam * z) := by
          rw [map_div₀, map_add, map_sub]
          have h1 : z * (starRingEnd ℂ z + starRingEnd ℂ lam) = 1 + starRingEnd ℂ lam * z := by
            rw [mul_add, hz_conj]; ring
          have h2 : z * (starRingEnd ℂ z - starRingEnd ℂ lam) = 1 - starRingEnd ℂ lam * z := by
            rw [mul_sub, hz_conj]; ring
          rw [← h1, ← h2]
          field_simp [hz_ne]
        have hsub_im : (z + lam) / (z - lam) - starRingEnd ℂ ((z + lam) / (z - lam)) =
            2 * Complex.I * ((((z + lam) / (z - lam)).im : ℝ) : ℂ) := by
          rw [Complex.sub_conj]
          push_cast
          ring
        have hsub_rat : (z + lam) / (z - lam) -
            (1 + starRingEnd ℂ lam * z) / (1 - starRingEnd ℂ lam * z) =
            2 * (lam - starRingEnd ℂ lam * z ^ 2) / ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by
          field_simp [hz_den1, hz_den2, hz_den2']
          ring
        rw [hconj_herg, hsub_rat] at hsub_im
        apply mul_left_cancel₀ (two_ne_zero' ℂ)
        linear_combination hsub_im
      have h_herg_re : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * z / ((z - lam) * (1 - starRingEnd ℂ lam * z)) =
          ((((z + lam) / (z - lam)).re : ℝ) : ℂ) := by
        have hp : (poissonKernel 0 lam z : ℂ) =
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * z / ((z - lam) * (1 - starRingEnd ℂ lam * z)) := by
          rw [poissonKernel_def, sub_zero, sub_zero, hz_norm, one_pow, hden_eq]
          push_cast
          have hnorm_ne : ((‖z - lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
            have : ‖z - lam‖ ≠ 0 := norm_ne_zero_iff.mpr hz_den1
            exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 this)
          field_simp [hz_ne, hnorm_ne]
        rw [← hp, Complex.poissonKernel_circle_eq_re_herglotz lam ξ]
      have h_znm1 : (starRingEnd ℂ z) ^ (n - 1) * z ^ (n - 1) = 1 := by
        rw [← mul_pow, mul_comm, hz_conj, one_pow]
      have h_zn : (starRingEnd ℂ z) ^ (n - 1) * z ^ n = z := by
        have hn_sub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        calc
          (starRingEnd ℂ z) ^ (n - 1) * z ^ n
              = (starRingEnd ℂ z) ^ (n - 1) * z ^ ((n - 1) + 1) := by rw [hn_sub]
          _ = ((starRingEnd ℂ z) ^ (n - 1) * z ^ (n - 1)) * z := by rw [pow_succ]; ring
          _ = z := by rw [h_znm1, one_mul]
      rw [hP_ker, hR_split]
      have hmain : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - 1) *
            (A * z ^ n + B * z ^ (n - 1) * (lam - starRingEnd ℂ lam * z ^ 2) +
              (z - lam) * (1 - starRingEnd ℂ lam * z) * D.eval z) /
            ((z - lam) * (1 - starRingEnd ℂ lam * z)) =
          A * (((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * z / ((z - lam) * (1 - starRingEnd ℂ lam * z))) +
            B * ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) *
              ((lam - starRingEnd ℂ lam * z ^ 2) / ((z - lam) * (1 - starRingEnd ℂ lam * z))) +
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - 1) * D.eval z := by
        have h1 : (starRingEnd ℂ z) ^ (n - 1) * (z ^ (n - 1) * (lam - starRingEnd ℂ lam * z ^ 2)) =
            lam - starRingEnd ℂ lam * z ^ 2 := by
          rw [← mul_assoc, h_znm1, one_mul]
        field_simp [hz_den1, hz_den2]
        calc
          (starRingEnd ℂ z) ^ (n - 1) *
              (A * z ^ n + B * z ^ (n - 1) * (lam - starRingEnd ℂ lam * z ^ 2) +
                (z - lam) * (1 - starRingEnd ℂ lam * z) * D.eval z)
              = A * ((starRingEnd ℂ z) ^ (n - 1) * z ^ n) +
                  B * ((starRingEnd ℂ z) ^ (n - 1) *
                    (z ^ (n - 1) * (lam - starRingEnd ℂ lam * z ^ 2))) +
                  (z - lam) * (1 - starRingEnd ℂ lam * z) *
                    ((starRingEnd ℂ z) ^ (n - 1) * D.eval z) := by ring
          _ = A * z + B * (lam - starRingEnd ℂ lam * z ^ 2) +
                (z - lam) * (1 - starRingEnd ℂ lam * z) *
                  ((starRingEnd ℂ z) ^ (n - 1) * D.eval z) := by rw [h_zn, h1]
          _ = _ := by ring
      rw [hmain, h_herg_re, h_herg_im]
      have hre_prod : A * ((((z + lam) / (z - lam)).re : ℝ) : ℂ) +
          B * ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (Complex.I * ((((z + lam) / (z - lam)).im : ℝ) : ℂ)) =
          (((u₁ * ((z + lam) / (z - lam))).re : ℝ) : ℂ) := by
        dsimp [A, B]
        have h1 : ((u₁.im / (1 - ‖lam‖ ^ 2) : ℝ) : ℂ) * Complex.I *
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (Complex.I * ((((z + lam) / (z - lam)).im : ℝ) : ℂ)) =
            -(((u₁.im * ((z + lam) / (z - lam)).im : ℝ) : ℂ)) := by
          calc
            ((u₁.im / (1 - ‖lam‖ ^ 2) : ℝ) : ℂ) * Complex.I *
                ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (Complex.I * ((((z + lam) / (z - lam)).im : ℝ) : ℂ))
                = (((u₁.im / (1 - ‖lam‖ ^ 2) * (1 - ‖lam‖ ^ 2) : ℝ) : ℂ) *
                    ((((z + lam) / (z - lam)).im : ℝ) : ℂ)) * (Complex.I * Complex.I) := by
                  push_cast; ring
            _ = (((u₁.im * ((z + lam) / (z - lam)).im : ℝ) : ℂ)) * (-1) := by
                  rw [div_mul_cancel₀ _ h1mlam_pos.ne', Complex.I_mul_I]; push_cast; ring
            _ = -(((u₁.im * ((z + lam) / (z - lam)).im : ℝ) : ℂ)) := by ring
        rw [h1, Complex.mul_re]
        push_cast
        ring
      rw [hre_prod]
    have hD_int_eq : ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ) ∂μ =
        ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ) ∂ν := by
      have hD_sum : D = ∑ j ∈ Finset.range (2 * (n - 1) + 1), C (D.coeff j) * X ^ j := by
        ext m
        simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
        split_ifs with hm
        · rfl
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD_deg (Nat.lt_of_not_le hm))
      have hfun_sum : (fun ξ : Circle ↦ (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ)) =
          fun ξ : Circle ↦ ∑ j ∈ Finset.range (2 * (n - 1) + 1),
            D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j) := by
        ext ξ
        conv_lhs => rw [hD_sum]
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_term : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ] (j : ℕ),
          Integrable (fun ξ : Circle ↦
            D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j)) ρ := fun ρ _ j ↦
        integrable_of_continuous_circle ρ (continuous_const.mul
          (((continuous_star.comp continuous_circle_coe).pow (n - 1)).mul
            (continuous_circle_coe.pow j)))
      have h_int_sum : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ] (s : Finset ℕ),
          (∫ ξ : Circle,
            ∑ j ∈ s, D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j) ∂ρ) =
          ∑ j ∈ s, D.coeff j *
            ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j ∂ρ := by
        intro ρ _ s
        have h_sum_int : ∀ t : Finset ℕ, Integrable
            (fun ξ : Circle ↦ ∑ j ∈ t,
              D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j)) ρ := by
          intro t
          induction t using Finset.induction with
          | empty => simp
          | @insert j t' hjt iht =>
            have h_eq : (fun ξ : Circle ↦ ∑ i ∈ insert j t',
                D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i)) =
                (fun ξ : Circle ↦ D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j)) +
                (fun ξ : Circle ↦ ∑ i ∈ t',
                  D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i)) := by
              ext ξ; exact Finset.sum_insert hjt
            rw [h_eq]
            exact (hint_term ρ j).add iht
        induction s using Finset.induction with
        | empty => simp
        | @insert j s' hjs ihs =>
          have h_eq : (fun ξ : Circle ↦ ∑ i ∈ insert j s',
              D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i)) =
              (fun ξ : Circle ↦ D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j)) +
              (fun ξ : Circle ↦ ∑ i ∈ s',
                D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i)) := by
            ext ξ; exact Finset.sum_insert hjs
          have hadd := integral_add (hint_term ρ j) (h_sum_int s')
          have hcongr : ∫ ξ : Circle, ∑ i ∈ insert j s',
              D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i) ∂ρ =
              ∫ ξ : Circle,
                (D.coeff j * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j) +
                 ∑ i ∈ s', D.coeff i * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ i)) ∂ρ :=
            integral_congr_ae (Eventually.of_forall fun ξ ↦ congrFun h_eq ξ)
          rw [hcongr, hadd, ihs, integral_const_mul, Finset.sum_insert hjs]
      rw [hfun_sum, h_int_sum μ, h_int_sum ν]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * (n - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1
      rcases le_or_gt j (n - 1) with hle | hgt
      · have hterm_eq : (fun ξ : Circle ↦ (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j) =
            fun ξ : Circle ↦ (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1 - j) := by
          ext ξ
          have hξ : starRingEnd ℂ (ξ : ℂ) * (ξ : ℂ) = 1 := by rw [Complex.conj_mul']; simp
          calc
            (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j
                = (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1 - j + j) * (ξ : ℂ) ^ j := by
                  rw [Nat.sub_add_cancel hle]
            _ = (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1 - j) * (starRingEnd ℂ (ξ : ℂ) * (ξ : ℂ)) ^ j := by
                  rw [pow_add, mul_assoc, ← mul_pow]
            _ = (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1 - j) := by rw [hξ, one_pow, mul_one]
        rw [hterm_eq]
        exact integral_conj_pow_eq_perturbedWallMeasure hsupp hn ha (n - 1 - j) (by omega)
      · have hterm_eq : (fun ξ : Circle ↦ (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j) =
            fun ξ : Circle ↦ (ξ : ℂ) ^ (j - (n - 1)) := by
          ext ξ
          have hξ : starRingEnd ℂ (ξ : ℂ) * (ξ : ℂ) = 1 := by rw [Complex.conj_mul']; simp
          calc
            (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ j
                = (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ ((n - 1) + (j - (n - 1))) := by
                  rw [Nat.add_sub_cancel' hgt.le]
            _ = (starRingEnd ℂ (ξ : ℂ) * (ξ : ℂ)) ^ (n - 1) * (ξ : ℂ) ^ (j - (n - 1)) := by
                  rw [pow_add, mul_pow, mul_assoc]
            _ = (ξ : ℂ) ^ (j - (n - 1)) := by rw [hξ, one_pow, one_mul]
        rw [hterm_eq]
        exact integral_pow_eq_perturbedWallMeasure hsupp hn ha (j - (n - 1)) (by omega)
    have h_herg_int_eq :
        ∫ ξ : Circle, (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ) ∂μ =
          ∫ ξ : Circle, (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ) ∂ν := by
      have hcont : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
          Integrable (fun ξ : Circle ↦ u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))) ρ :=
        fun ρ _ ↦ integrable_of_continuous_circle ρ
          (continuous_const.mul ((continuous_circle_coe.add continuous_const).div
            (continuous_circle_coe.sub continuous_const)
            (circle_sub_ne_zero (mem_ball_zero_iff.mpr hlam))))
      have hcomm : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
          ∫ ξ : Circle, (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ) ∂ρ =
            (((u₁ * ρ.herglotzTransform lam).re : ℝ) : ℂ) := fun ρ _ ↦ by
        have hint_re : Integrable (fun ξ : Circle ↦
            (u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re) ρ :=
          Complex.reCLM.integrable_comp (hcont ρ)
        have h_of : (fun ξ : Circle ↦
            (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ)) =
            fun ξ : Circle ↦
              Complex.ofRealCLM ((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re) := rfl
        rw [h_of, Complex.ofRealCLM.integral_comp_comm hint_re, Complex.ofRealCLM_apply]
        congr 1
        change (∫ ξ : Circle, Complex.reCLM (u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))) ∂ρ) =
          Complex.reCLM (u₁ * ρ.herglotzTransform lam)
        rw [Complex.reCLM.integral_comp_comm (hcont ρ), integral_const_mul,
          ← Measure.herglotzTransform_def]
      rw [hcomm μ, hcomm ν, herglotzTransform_perturbedWallMeasure_eq_self hsupp hn hlam]
    have h_int_eq :
        ∫ ξ : Circle, ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) : ℝ) : ℂ) ∂μ =
          ∫ ξ : Circle, ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) : ℝ) : ℂ) ∂ν := by
      have hint1 : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
          Integrable (fun ξ : Circle ↦
            (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ)) ρ := fun ρ _ ↦
        integrable_of_continuous_circle ρ
          (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_const.mul
            ((continuous_circle_coe.add continuous_const).div
              (continuous_circle_coe.sub continuous_const)
              (circle_sub_ne_zero (mem_ball_zero_iff.mpr hlam))))))
      have hint2 : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
          Integrable (fun ξ : Circle ↦
            ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ)) ρ :=
        fun ρ _ ↦ integrable_of_continuous_circle ρ
          ((continuous_const.mul ((continuous_star.comp continuous_circle_coe).pow (n - 1))).mul
            (D.continuous.comp continuous_circle_coe))
      have hcongr_fun : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
          ∫ ξ : Circle, ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) : ℝ) : ℂ) ∂ρ =
            ∫ ξ : Circle, (((u₁ * (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam))).re : ℝ) : ℂ) ∂ρ +
              ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) *
                ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) * D.eval (ξ : ℂ) ∂ρ :=
        fun ρ _ ↦ by
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (hint1 ρ) (hint2 ρ)]
        congr 1
        simp_rw [mul_assoc, integral_const_mul]
      rw [hcongr_fun μ, hcongr_fun ν, h_herg_int_eq, hD_int_eq]
    have hint_real : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
        ∫ ξ : Circle, ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) : ℝ) : ℂ) ∂ρ =
          ((∫ ξ : Circle, ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) ∂ρ : ℝ) : ℂ) :=
      fun ρ _ ↦ by
        have hint : Integrable (fun ξ : Circle ↦
            ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) ρ := by
          have hP_cont : Continuous (fun ξ : Circle ↦ ‖P.eval (ξ : ℂ)‖ ^ 2) :=
            (P.continuous.comp continuous_circle_coe).norm.pow 2
          exact integrable_of_continuous_circle ρ
            (hP_cont.mul (continuous_poissonKernel_circle hlam))
        exact Complex.ofRealCLM.integral_comp_comm hint
    rw [hint_real μ, hint_real ν] at h_int_eq
    exact (Complex.ofReal_injective h_int_eq).trans hν_int

/-- Szegő entropy monotonicity under Geronimus Schur-wall perturbation:
`szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n λ)) λ ≤ szegoEntropy μ λ`. -/
theorem szegoEntropy_perturbedWallMeasure_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n lam)) lam ≤
      szegoEntropy μ lam := by
  have hsupp : μ.support.Infinite := hμ.infinite_support
  let a := perturbedWallParam μ n lam
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  let ν := perturbedWallMeasure μ n a
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_perturbedWallMeasure hsupp hn ha
  let P := opucPerturbedPhiStar μ n a
  have hP_pos : ∀ ξ : Circle, 0 < ‖P.eval (ξ : ℂ)‖ ^ 2 := fun ξ ↦
    pow_pos (norm_pos_iff.mpr
      (Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (by simp))) 2
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) :=
    continuous_poissonKernel_circle hlam
  have hker_nn : ∀ ξ : Circle, 0 ≤ poissonKernel 0 lam (ξ : ℂ) := fun ξ ↦
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hlam.le)
  have hker_eq : ∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂ν =
      ∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂μ := by
    have hcomm : ∀ (ρ : Measure Circle) [IsFiniteMeasure ρ],
        ((∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂ρ : ℝ) : ℂ) =
          (((ρ.herglotzTransform lam).re : ℝ) : ℂ) := fun ρ _ ↦ by
      have hint_c : Integrable (fun ξ : Circle ↦ ((ξ : ℂ) + lam) / ((ξ : ℂ) - lam)) ρ :=
        integrable_of_continuous_circle ρ ((continuous_circle_coe.add continuous_const).div
          (continuous_circle_coe.sub continuous_const)
          (circle_sub_ne_zero (mem_ball_zero_iff.mpr hlam)))
      have hcongr : (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) =
          fun ξ : Circle ↦ (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam)).re :=
        funext fun ξ ↦ Complex.poissonKernel_circle_eq_re_herglotz lam ξ
      rw [hcongr]
      change ((∫ ξ : Circle, Complex.reCLM (((ξ : ℂ) + lam) / ((ξ : ℂ) - lam)) ∂ρ : ℝ) : ℂ) =
        (((Complex.reCLM (ρ.herglotzTransform lam) : ℝ) : ℂ))
      rw [Complex.reCLM.integral_comp_comm hint_c, ← Measure.herglotzTransform_def]
    exact Complex.ofReal_injective (by
      rw [hcomm ν, hcomm μ, herglotzTransform_perturbedWallMeasure_eq_self hsupp hn hlam])
  let wμ : Circle → ℝ := fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal
  let wν : Circle → ℝ := fun ξ ↦ (ν.rnDeriv circleLebesgueMeasure ξ).toReal
  have hrn_ν : wν =ᵐ[circleLebesgueMeasure] fun ξ : Circle ↦ (‖P.eval (ξ : ℂ)‖ ^ 2)⁻¹ := by
    filter_upwards [rnDeriv_perturbedWallMeasure_ae hsupp hn ha] with ξ hξ
    dsimp [wν]
    rw [hξ, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
  have hwμ_int : Integrable wμ circleLebesgueMeasure := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    exact (lt_of_le_of_lt Measure.lintegral_rnDeriv_le (measure_lt_top μ Set.univ)).ne
  have hPnorm_cont : Continuous
      (fun ξ : Circle ↦ ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) :=
    ((P.continuous.comp continuous_circle_coe).norm.pow 2).mul hker_cont
  have hwd_le : ∫ ξ : Circle, (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ
      ∂circleLebesgueMeasure ≤ 1 := by
    have hwd_eq : ∫ ξ : Circle, (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ
        ∂circleLebesgueMeasure =
        ∫ ξ : Circle, ‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)
          ∂(circleLebesgueMeasure.withDensity (μ.rnDeriv circleLebesgueMeasure)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (μ.rnDeriv_lt_top circleLebesgueMeasure)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      change (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ =
        wμ ξ * (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ))
      ring
    rw [hwd_eq]
    refine (integral_mono_measure (Measure.withDensity_rnDeriv_le μ circleLebesgueMeasure)
      (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (hker_nn ξ))
      (integrable_of_continuous_circle _ hPnorm_cont)).trans_eq ?_
    exact integral_norm_sq_perturbedPhiStar_mul_poissonKernel hsupp hn hlam
  have hint_prod : Integrable
      (fun ξ : Circle ↦ (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ)
      circleLebesgueMeasure := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hPnorm_cont.continuousOn
    have hint := hwμ_int.bdd_mul hPnorm_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
    simpa only [mul_comm] using hint
  have hint_log_ν : Integrable (fun ξ : Circle ↦ Real.log (wν ξ) * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    (isSzegoMeasure_perturbedWallMeasure hsupp hn ha).integrable_log_mul_poissonKernel hlam
  have hint_log_μ : Integrable (fun ξ : Circle ↦ Real.log (wμ ξ) * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    hμ.integrable_log_mul_poissonKernel hlam
  have hlog_sub_le : ∫ ξ : Circle,
      (Real.log (wμ ξ) * poissonKernel 0 lam (ξ : ℂ) -
        Real.log (wν ξ) * poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure ≤ 0 := by
    have hae : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
        Real.log (wμ ξ) * poissonKernel 0 lam (ξ : ℂ) -
          Real.log (wν ξ) * poissonKernel 0 lam (ξ : ℂ) ≤
          (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ -
            poissonKernel 0 lam (ξ : ℂ) := by
      filter_upwards [hμ.1, hrn_ν] with ξ hwμ_pos hwν_eq
      have hpos : 0 < ‖P.eval (ξ : ℂ)‖ ^ 2 * wμ ξ := mul_pos (hP_pos ξ) hwμ_pos
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_mul (hP_pos ξ).ne' hwμ_pos.ne'] at hle
      have hlog_ν : Real.log (wν ξ) = -Real.log (‖P.eval (ξ : ℂ)‖ ^ 2) := by
        rw [hwν_eq, Real.log_inv]
      rw [hlog_ν]
      have hmul := mul_le_mul_of_nonneg_right hle (hker_nn ξ)
      linarith
    have hint_rhs : Integrable (fun ξ : Circle ↦
        (‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ -
          poissonKernel 0 lam (ξ : ℂ)) circleLebesgueMeasure :=
      hint_prod.sub (integrable_of_continuous_circle circleLebesgueMeasure hker_cont)
    have hmono := integral_mono_ae (hint_log_μ.sub hint_log_ν) hint_rhs hae
    change ∫ ξ : Circle,
        (Real.log (wμ ξ) * poissonKernel 0 lam (ξ : ℂ) -
          Real.log (wν ξ) * poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure ≤
      ∫ ξ : Circle,
        ((‖P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) * wμ ξ -
          poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure at hmono
    rw [integral_sub hint_prod (integrable_of_continuous_circle circleLebesgueMeasure hker_cont),
      integral_poissonKernel_circleLebesgueMeasure hlam] at hmono
    linarith
  rw [integral_sub hint_log_μ hint_log_ν] at hlog_sub_le
  rw [szegoEntropy_def, szegoEntropy_def, hker_eq]
  linarith

/-- Existence of a Schur-wall perturbation decreasing Szegő relative entropy at `λ`. -/
theorem exists_perturbedWallParam_szegoEntropy_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ∃ a : ℂ, ‖a‖ < 1 ∧
      IsProbabilityMeasure (perturbedWallMeasure μ n a) ∧
      IsSzegoMeasure (perturbedWallMeasure μ n a) ∧
      szegoEntropy (perturbedWallMeasure μ n a) lam ≤ szegoEntropy μ lam :=
  ⟨perturbedWallParam μ n lam,
    norm_perturbedWallParam_lt_one hμ.infinite_support n hlam,
    isProbabilityMeasure_perturbedWallMeasure hμ.infinite_support hn
      (norm_perturbedWallParam_lt_one hμ.infinite_support n hlam),
    isSzegoMeasure_perturbedWallMeasure hμ.infinite_support hn
      (norm_perturbedWallParam_lt_one hμ.infinite_support n hlam),
    szegoEntropy_perturbedWallMeasure_le hμ hn hlam⟩

/-! ### Harmonic Log–Poisson Identity and L² Approximation for Perturbed Reflected Polynomials -/

private lemma continuous_multiset_prod_circle_sub (s : Multiset ℂ) :
    Continuous (fun ξ : Circle ↦ (s.map (fun x ↦ (ξ : ℂ) - x)).prod) := by
  induction s using Multiset.induction with
  | empty => simp [continuous_const]
  | @cons x t iht =>
    have h_eq : (fun ξ : Circle ↦ ((x ::ₘ t).map (fun y ↦ (ξ : ℂ) - y)).prod) =
        fun ξ : Circle ↦ ((ξ : ℂ) - x) * (t.map (fun y ↦ (ξ : ℂ) - y)).prod := by
      ext ξ; simp [Multiset.map_cons, Multiset.prod_cons]
    rw [h_eq]
    exact (continuous_circle_coe.sub continuous_const).mul iht

private lemma integral_log_norm_sub_mul_poissonKernel {r lam : ℂ} (hr : 1 < ‖r‖)
    (hlam : ‖lam‖ < 1) :
    ∫ ξ : Circle, Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure =
      Real.log ‖lam - r‖ := by
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hr_pos : 0 < ‖r‖ := by linarith
  have hslit : ∀ w ∈ closedBall (0 : ℂ) 1, 1 - w / r ∈ Complex.slitPlane := fun w hw ↦ by
    have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    have hdiv : ‖w / r‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hr_pos).mpr (hw_le.trans_lt hr)
    have hre_lt : (w / r).re < 1 :=
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm (w / r))).trans_lt hdiv
    exact Or.inl (by simp; linarith)
  let g : ℂ → ℂ := fun w ↦ Complex.log (1 - w / r)
  have hg_diff : DifferentiableOn ℂ g (closedBall 0 1) := fun w hw ↦ by
    have hlin : DifferentiableAt ℂ (fun x : ℂ ↦ 1 - x / r) w :=
      (differentiableAt_const _).sub (differentiableAt_id.div_const r)
    exact (Complex.differentiableAt_log (hslit w hw)).comp w hlin |>.differentiableWithinAt
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 zero_ne_one.symm
  have hg_dc : DiffContOnCl ℂ g (ball 0 1) :=
    ⟨hg_diff.mono ball_subset_closedBall, hcl ▸ hg_diff.continuousOn⟩
  have havg := hg_dc.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using hlam)
  have hre := congrArg Complex.re havg
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) :=
    continuous_poissonKernel_circle hlam
  have hg_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ) • g (ξ : ℂ)) :=
    hker_cont.smul (hg_diff.continuousOn.comp_continuous continuous_circle_coe fun ξ ↦
      mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)
  rw [← integral_circleLebesgueMeasure_eq_circleAverage (poissonKernel 0 lam • g)] at hre
  have hint_c : Integrable (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ) • g (ξ : ℂ))
      circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure hg_cont
  change Complex.reCLM (∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) • g (ξ : ℂ)
      ∂circleLebesgueMeasure) = (g lam).re at hre
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  have h_one_sub : ∫ ξ : Circle, Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ)
      ∂circleLebesgueMeasure = Real.log ‖1 - lam / r‖ := by
    have hcongr : (fun ξ : Circle ↦
        Complex.reCLM (poissonKernel 0 lam (ξ : ℂ) • g (ξ : ℂ))) =
        fun ξ : Circle ↦ Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ) := by
      ext ξ
      simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, g, Complex.log_re]
      ring
    rw [hcongr] at hre
    simpa only [g, Complex.log_re] using hre
  have hsub_eq : ∀ w : ℂ, ‖w‖ ≤ 1 → Real.log ‖w - r‖ = Real.log ‖r‖ + Real.log ‖1 - w / r‖ := by
    intro w hw
    have hw_ne : 1 - w / r ≠ 0 :=
      Complex.slitPlane_ne_zero (hslit w (mem_closedBall_zero_iff.mpr hw))
    have hnorm_eq : ‖w - r‖ = ‖r‖ * ‖1 - w / r‖ := by
      calc
        ‖w - r‖ = ‖r * (1 - w / r)‖ := by
              rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_ne, norm_sub_rev]
        _ = ‖r‖ * ‖1 - w / r‖ := norm_mul _ _
    rw [hnorm_eq, Real.log_mul hr_pos.ne' (norm_ne_zero_iff.mpr hw_ne)]
  have hint1 : Integrable (fun ξ : Circle ↦ Real.log ‖r‖ * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    (integrable_of_continuous_circle circleLebesgueMeasure hker_cont).const_mul _
  have hint2 : Integrable
      (fun ξ : Circle ↦ Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure := by
    have hc : Continuous (fun ξ : Circle ↦ Real.log ‖1 - (ξ : ℂ) / r‖) :=
      Continuous.log ((continuous_const.sub (continuous_circle_coe.div_const r)).norm)
        fun ξ ↦ norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hslit (ξ : ℂ) (by simp)))
    exact integrable_of_continuous_circle circleLebesgueMeasure (hc.mul hker_cont)
  have hcongr : (fun ξ : Circle ↦ Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ)) =
      fun ξ : Circle ↦
        Real.log ‖r‖ * poissonKernel 0 lam (ξ : ℂ) +
          Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ) := by
    ext ξ
    rw [hsub_eq (ξ : ℂ) (Circle.norm_coe ξ).le]
    ring
  calc
    ∫ ξ : Circle, Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure
        = ∫ ξ : Circle,
            Real.log ‖r‖ * poissonKernel 0 lam (ξ : ℂ) +
              Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure := by
          rw [hcongr]
    _ = ∫ ξ : Circle, Real.log ‖r‖ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure +
          ∫ ξ : Circle, Real.log ‖1 - (ξ : ℂ) / r‖ * poissonKernel 0 lam (ξ : ℂ)
            ∂circleLebesgueMeasure := integral_add hint1 hint2
    _ = Real.log ‖r‖ + Real.log ‖1 - lam / r‖ := by
          rw [integral_const_mul, integral_poissonKernel_circleLebesgueMeasure hlam, mul_one,
            h_one_sub]
    _ = Real.log ‖lam - r‖ := (hsub_eq lam hlam.le).symm

/-- Harmonic log–Poisson mean value identity for any complex polynomial `p : ℂ[X]` having no
zeros in `closedBall 0 1`: for `‖λ‖ < 1`,
`∫ ξ : Circle, log ‖p(ξ)‖^2 P_λ(ξ) dm(ξ) = log ‖p(λ)‖^2`. -/
theorem integral_log_norm_sq_mul_poissonKernel_of_nonvanishing (p : ℂ[X])
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ∫ ξ : Circle, Real.log (‖p.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ)
        ∂circleLebesgueMeasure =
      Real.log (‖p.eval lam‖ ^ 2) := by
  have hp_ne : p ≠ 0 := by
    intro h0
    have := hp 0 (by norm_num)
    simp [h0] at this
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hsplit := IsAlgClosed.splits (p := p)
  have hroots : ∀ r ∈ p.roots, 1 < ‖r‖ := fun r hr ↦ by
    by_contra! hle
    exact hp r hle ((mem_roots'.mp hr).2)
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) :=
    continuous_poissonKernel_circle hlam
  have h_multiset : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 < ‖r‖) →
      ∫ ξ : Circle,
          Real.log ‖(s.map (fun r ↦ (ξ : ℂ) - r)).prod‖ * poissonKernel 0 lam (ξ : ℂ)
          ∂circleLebesgueMeasure =
        Real.log ‖(s.map (fun r ↦ lam - r)).prod‖ := by
    intro s hs
    induction s using Multiset.induction with
    | empty => simp
    | @cons r s' ih =>
      have hr : 1 < ‖r‖ := hs r (Multiset.mem_cons_self r s')
      have hs' : ∀ x ∈ s', 1 < ‖x‖ := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      have h_ne_r : ∀ w : ℂ, ‖w‖ ≤ 1 → w - r ≠ 0 := fun w hw h0 ↦ by
        have hwr : w = r := sub_eq_zero.mp h0
        subst hwr
        linarith
      have h_ne_s' : ∀ w : ℂ, ‖w‖ ≤ 1 → (s'.map (fun x ↦ w - x)).prod ≠ 0 := fun w hw h0 ↦ by
        obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
        have hx_gt := hs' x hx
        have hwx : w = x := sub_eq_zero.mp hx0
        subst hwx
        linarith
      have hlog_eq : ∀ w : ℂ, ‖w‖ ≤ 1 →
          Real.log ‖((r ::ₘ s').map (fun x ↦ w - x)).prod‖ =
            Real.log ‖w - r‖ + Real.log ‖(s'.map (fun x ↦ w - x)).prod‖ := fun w hw ↦ by
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        exact Real.log_mul (norm_ne_zero_iff.mpr (h_ne_r w hw))
          (norm_ne_zero_iff.mpr (h_ne_s' w hw))
      have hint1 : Integrable
          (fun ξ : Circle ↦ Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ))
          circleLebesgueMeasure := by
        have hc : Continuous (fun ξ : Circle ↦ Real.log ‖(ξ : ℂ) - r‖) :=
          Continuous.log ((continuous_circle_coe.sub continuous_const).norm)
            fun ξ ↦ norm_ne_zero_iff.mpr (h_ne_r (ξ : ℂ) (Circle.norm_coe ξ).le)
        exact integrable_of_continuous_circle circleLebesgueMeasure (hc.mul hker_cont)
      have hint2 : Integrable
          (fun ξ : Circle ↦
            Real.log ‖(s'.map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ))
          circleLebesgueMeasure := by
        have hc : Continuous (fun ξ : Circle ↦ Real.log ‖(s'.map (fun x ↦ (ξ : ℂ) - x)).prod‖) :=
          Continuous.log (continuous_multiset_prod_circle_sub s').norm
            fun ξ ↦ norm_ne_zero_iff.mpr (h_ne_s' (ξ : ℂ) (Circle.norm_coe ξ).le)
        exact integrable_of_continuous_circle circleLebesgueMeasure (hc.mul hker_cont)
      have hcongr : (fun ξ : Circle ↦
            Real.log ‖((r ::ₘ s').map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ)) =
          fun ξ : Circle ↦
            Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ) +
              Real.log ‖(s'.map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ) := by
        ext ξ
        rw [hlog_eq (ξ : ℂ) (Circle.norm_coe ξ).le]
        ring
      calc
        ∫ ξ : Circle,
            Real.log ‖((r ::ₘ s').map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ)
            ∂circleLebesgueMeasure
            = ∫ ξ : Circle,
                Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ) +
                  Real.log ‖(s'.map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ)
                ∂circleLebesgueMeasure := by rw [hcongr]
        _ = ∫ ξ : Circle, Real.log ‖(ξ : ℂ) - r‖ * poissonKernel 0 lam (ξ : ℂ)
                ∂circleLebesgueMeasure +
              ∫ ξ : Circle,
                Real.log ‖(s'.map (fun x ↦ (ξ : ℂ) - x)).prod‖ * poissonKernel 0 lam (ξ : ℂ)
                ∂circleLebesgueMeasure := integral_add hint1 hint2
        _ = Real.log ‖lam - r‖ + Real.log ‖(s'.map (fun x ↦ lam - x)).prod‖ := by
              rw [integral_log_norm_sub_mul_poissonKernel hr hlam, ih hs']
        _ = Real.log ‖((r ::ₘ s').map (fun x ↦ lam - x)).prod‖ := (hlog_eq lam hlam.le).symm
  have h_log_p : ∀ w : ℂ, ‖w‖ ≤ 1 →
      Real.log (‖p.eval w‖ ^ 2) =
        2 * Real.log ‖p.leadingCoeff‖ + 2 * Real.log ‖(p.roots.map (fun r ↦ w - r)).prod‖ := by
    intro w hw
    have hprod_ne : (p.roots.map (fun r ↦ w - r)).prod ≠ 0 := by
      intro h0
      obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      have hr_gt := hroots r hr
      have hwr : w = r := sub_eq_zero.mp hr0
      subst hwr
      linarith
    have heval := hsplit.eval_eq_prod_roots w
    rw [Real.log_pow, Nat.cast_ofNat, heval, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hlead_ne) (norm_ne_zero_iff.mpr hprod_ne)]
    ring
  have hint_const : Integrable (fun ξ : Circle ↦
      (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ)) circleLebesgueMeasure :=
    (integrable_of_continuous_circle circleLebesgueMeasure hker_cont).const_mul _
  have hint_prod : Integrable (fun ξ : Circle ↦
      2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ * poissonKernel 0 lam (ξ : ℂ)))
      circleLebesgueMeasure := by
    have hp_cont : Continuous (fun ξ : Circle ↦ Real.log (‖p.eval (ξ : ℂ)‖ ^ 2)) :=
      Continuous.log ((p.continuous.comp continuous_circle_coe).norm.pow 2)
        fun ξ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hp (ξ : ℂ) (Circle.norm_coe ξ).le))
    have h_eq : (fun ξ : Circle ↦
        2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ * poissonKernel 0 lam (ξ : ℂ))) =
        (fun ξ : Circle ↦ Real.log (‖p.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ)) -
        fun ξ : Circle ↦ (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ) := by
      ext ξ
      change 2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ *
          poissonKernel 0 lam (ξ : ℂ)) =
        Real.log (‖p.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ) -
          (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ)
      rw [h_log_p (ξ : ℂ) (Circle.norm_coe ξ).le]
      ring
    rw [h_eq]
    exact (integrable_of_continuous_circle circleLebesgueMeasure (hp_cont.mul hker_cont)).sub
      hint_const
  have hcongr : (fun ξ : Circle ↦ Real.log (‖p.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ)) =
      fun ξ : Circle ↦
        (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ) +
          2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ *
            poissonKernel 0 lam (ξ : ℂ)) := by
    ext ξ
    rw [h_log_p (ξ : ℂ) (Circle.norm_coe ξ).le]
    ring
  calc
    ∫ ξ : Circle, Real.log (‖p.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ)
        ∂circleLebesgueMeasure
        = ∫ ξ : Circle,
            (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ) +
              2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ *
                poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure := by rw [hcongr]
    _ = ∫ ξ : Circle, (2 * Real.log ‖p.leadingCoeff‖) * poissonKernel 0 lam (ξ : ℂ)
            ∂circleLebesgueMeasure +
          ∫ ξ : Circle,
            2 * (Real.log ‖(p.roots.map (fun r ↦ (ξ : ℂ) - r)).prod‖ *
              poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure :=
          integral_add hint_const hint_prod
    _ = 2 * Real.log ‖p.leadingCoeff‖ + 2 * Real.log ‖(p.roots.map (fun r ↦ lam - r)).prod‖ := by
          rw [integral_const_mul, integral_const_mul,
            integral_poissonKernel_circleLebesgueMeasure hlam, mul_one, h_multiset p.roots hroots]
    _ = Real.log (‖p.eval lam‖ ^ 2) := (h_log_p lam hlam.le).symm

/-- Exact L² Poisson identity for outer-normalized perturbed reflected polynomials:
for `1 ≤ n`, `‖a‖ < 1`, and `‖λ‖ < 1`,
`∫ ξ : Circle, ‖φ̃_n^*(λ) / φ̃_n^*(ξ) - 1‖^2 P_λ(ξ) dm(ξ) =`
`  exp (szegoEntropy (perturbedWallMeasure μ n a) λ) - 1`. -/
theorem integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn : 1 ≤ n) {a lam : ℂ} (ha : ‖a‖ < 1) (hlam : ‖lam‖ < 1) :
    ∫ ξ : Circle,
        ‖(opucPerturbedPhiStar μ n a).eval lam /
          (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure =
      Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1 := by
  let P := opucPerturbedPhiStar μ n a
  let ν := perturbedWallMeasure μ n a
  have hP_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0 :=
    fun z hz ↦ Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hz
  have h_log_int := integral_log_norm_sq_mul_poissonKernel_of_nonvanishing P hP_ne hlam
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) :=
    continuous_poissonKernel_circle hlam
  have h_ent_exp : Real.exp (szegoEntropy ν lam) =
      ∫ ξ : Circle, ‖P.eval lam / P.eval (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)
        ∂circleLebesgueMeasure := by
    have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_perturbedWallMeasure hsupp hn ha
    have hrn : (fun ξ : Circle ↦
        Real.log (ν.rnDeriv circleLebesgueMeasure ξ).toReal * poissonKernel 0 lam (ξ : ℂ)) =ᵐ[
          circleLebesgueMeasure]
        fun ξ : Circle ↦ -Real.log (‖P.eval (ξ : ℂ)‖ ^ 2) * poissonKernel 0 lam (ξ : ℂ) := by
      filter_upwards [rnDeriv_perturbedWallMeasure_ae hsupp hn ha] with ξ hξ
      rw [hξ, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), Real.log_inv]
    have h_ent_log : ∫ ξ : Circle,
        Real.log (ν.rnDeriv circleLebesgueMeasure ξ).toReal * poissonKernel 0 lam (ξ : ℂ)
        ∂circleLebesgueMeasure = -Real.log (‖P.eval lam‖ ^ 2) := by
      rw [integral_congr_ae hrn]
      simp_rw [neg_mul]
      rw [integral_neg, h_log_int]
    have hker_pos : 0 < ∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂ν := by
      have hmin : 0 < (1 - ‖lam‖) / (1 + ‖lam‖) := div_pos (sub_pos.mpr hlam) (by positivity)
      have hle : ∀ ξ : Circle, (1 - ‖lam‖) / (1 + ‖lam‖) ≤ poissonKernel 0 lam (ξ : ℂ) :=
        fun ξ ↦ by
          rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
          have h1_pos : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam
          have h2_pos : 0 < 1 + ‖lam‖ := by positivity
          have hnum : 1 - ‖lam‖ ^ 2 = (1 - ‖lam‖) * (1 + ‖lam‖) := by ring
          have hden_le : ‖(ξ : ℂ) - lam‖ ≤ 1 + ‖lam‖ :=
            (norm_sub_le (ξ : ℂ) lam).trans (by rw [Circle.norm_coe])
          have hden_pos : 0 < ‖(ξ : ℂ) - lam‖ := by
            have := norm_sub_norm_le (ξ : ℂ) lam
            rw [Circle.norm_coe] at this
            linarith
          calc
            (1 - ‖lam‖) / (1 + ‖lam‖) = ((1 - ‖lam‖) * (1 + ‖lam‖)) / (1 + ‖lam‖) ^ 2 := by
              field_simp [h2_pos.ne']
            _ ≤ ((1 - ‖lam‖) * (1 + ‖lam‖)) / ‖(ξ : ℂ) - lam‖ ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg h1_pos.le h2_pos.le) (pow_pos hden_pos 2)
                (pow_le_pow_left₀ (norm_nonneg _) hden_le 2)
            _ = (1 - ‖lam‖ ^ 2) / ‖(ξ : ℂ) - lam‖ ^ 2 := by rw [hnum]
      have hmono := integral_mono (integrable_const ((1 - ‖lam‖) / (1 + ‖lam‖)))
        (integrable_of_continuous_circle ν hker_cont) hle
      simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul] at hmono
      exact hmin.trans_le hmono
    rw [szegoEntropy_def, h_ent_log, sub_neg_eq_add, Real.exp_add, Real.exp_log hker_pos,
      Real.exp_log (pow_pos (norm_pos_iff.mpr (hP_ne lam hlam.le)) 2)]
    rw [integral_perturbedWallMeasure hsupp hn ha (fun ζ ↦ poissonKernel 0 lam ζ),
      ← integral_circleLebesgueMeasure_eq_circleAverage
        (fun ζ : ℂ ↦ (‖P.eval ζ‖ ^ 2)⁻¹ • poissonKernel 0 lam ζ),
      mul_comm _ (‖P.eval lam‖ ^ 2), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [norm_div, div_pow, div_eq_mul_inv]
    ring
  let f : ℂ → ℂ := fun z ↦ P.eval lam / P.eval z
  have hf_diff : DifferentiableOn ℂ f (closedBall 0 1) := fun w hw ↦
    ((differentiableAt_const _).div (P.differentiable.differentiableAt)
      (hP_ne w (mem_closedBall_zero_iff.mp hw))).differentiableWithinAt
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 zero_ne_one.symm
  have hf_dc : DiffContOnCl ℂ f (ball 0 1) :=
    ⟨hf_diff.mono ball_subset_closedBall, hcl ▸ hf_diff.continuousOn⟩
  have havg := hf_dc.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using hlam)
  have h_re_avg : ∫ ξ : Circle, (f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ)
      ∂circleLebesgueMeasure = 1 := by
    have hre := congrArg Complex.re havg
    have hflam : (f lam).re = 1 := by
      dsimp [f]; rw [div_self (hP_ne lam hlam.le), Complex.one_re]
    have hcont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ) • f (ξ : ℂ)) :=
      hker_cont.smul (hf_diff.continuousOn.comp_continuous continuous_circle_coe fun ξ ↦
        mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)
    rw [← integral_circleLebesgueMeasure_eq_circleAverage (poissonKernel 0 lam • f)] at hre
    have hint_c := integrable_of_continuous_circle circleLebesgueMeasure hcont
    change Complex.reCLM (∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) • f (ξ : ℂ)
      ∂circleLebesgueMeasure) = (f lam).re at hre
    rw [← Complex.reCLM.integral_comp_comm hint_c, hflam] at hre
    convert hre using 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp [Complex.real_smul, mul_comm]
  have hf_cont_c : Continuous (fun ξ : Circle ↦ f (ξ : ℂ)) :=
    hf_diff.continuousOn.comp_continuous continuous_circle_coe fun ξ ↦
      mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le
  have hint_sq : Integrable (fun ξ : Circle ↦ ‖f (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure ((hf_cont_c.norm.pow 2).mul hker_cont)
  have hint_2re : Integrable (fun ξ : Circle ↦ 2 * ((f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ)))
      circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure
      ((continuous_const.mul ((Complex.continuous_re.comp hf_cont_c).mul hker_cont)))
  have hint_1 : Integrable (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure hker_cont
  have hcongr : (fun ξ : Circle ↦ ‖f (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) =
      fun ξ : Circle ↦
        (‖f (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) -
          2 * ((f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ))) +
          poissonKernel 0 lam (ξ : ℂ) := by
    ext ξ
    have hnsq : ‖f (ξ : ℂ) - 1‖ ^ 2 = ‖f (ξ : ℂ)‖ ^ 2 - 2 * (f (ξ : ℂ)).re + 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_one]
      simp
      ring
    rw [hnsq]
    ring
  calc
    ∫ ξ : Circle,
        ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)
        ∂circleLebesgueMeasure
        = ∫ ξ : Circle,
            (‖f (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) -
              2 * ((f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ))) +
              poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure := by
          change ∫ ξ : Circle, ‖f (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)
              ∂circleLebesgueMeasure = _
          rw [hcongr]
    _ = ∫ ξ : Circle,
            (‖f (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) -
              2 * ((f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ))) ∂circleLebesgueMeasure +
          ∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure :=
          integral_add (hint_sq.sub hint_2re) hint_1
    _ = (∫ ξ : Circle, ‖f (ξ : ℂ)‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure -
          ∫ ξ : Circle, 2 * ((f (ξ : ℂ)).re * poissonKernel 0 lam (ξ : ℂ))
            ∂circleLebesgueMeasure) +
          ∫ ξ : Circle, poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure := by
          rw [integral_sub hint_sq hint_2re]
    _ = Real.exp (szegoEntropy ν lam) - 2 * 1 + 1 := by
          rw [integral_const_mul, h_re_avg, integral_poissonKernel_circleLebesgueMeasure hlam,
            h_ent_exp]
    _ = Real.exp (szegoEntropy ν lam) - 1 := by ring

/-! ### Blaschke Quotient and L² Poisson Approximation Bound -/

/-- The perturbed Blaschke quotient `b̃_n(z) = φ̃_n(z) / φ̃_n^*(z)`. -/
def perturbedBlaschke (μ : Measure Circle) (n : ℕ) (a z : ℂ) : ℂ :=
  (opucPerturbedPhi μ n a).eval z / (opucPerturbedPhiStar μ n a).eval z

/-- Definitional unfolding of `perturbedBlaschke`. -/
theorem perturbedBlaschke_def (μ : Measure Circle) (n : ℕ) (a z : ℂ) :
    perturbedBlaschke μ n a z =
      (opucPerturbedPhi μ n a).eval z / (opucPerturbedPhiStar μ n a).eval z := rfl

/-- The unimodular phase factor `α = conj(φ̃_n^*(λ)) / φ̃_n^*(λ)`. -/
def perturbedPhase (μ : Measure Circle) (n : ℕ) (a lam : ℂ) : ℂ :=
  starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval lam) /
    (opucPerturbedPhiStar μ n a).eval lam

/-- Definitional unfolding of `perturbedPhase`. -/
theorem perturbedPhase_def (μ : Measure Circle) (n : ℕ) (a lam : ℂ) :
    perturbedPhase μ n a lam =
      starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval lam) /
        (opucPerturbedPhiStar μ n a).eval lam := rfl

private lemma opucPerturbedPhi_eval_circle {μ : Measure Circle} (n : ℕ) (a : ℂ) (ξ : Circle) :
    (opucPerturbedPhi μ n a).eval (ξ : ℂ) =
      (ξ : ℂ) ^ n * starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval (ξ : ℂ)) := by
  have hstar : circleStar n (opucPerturbedPhiStar μ n a) = opucPerturbedPhi μ n a := by
    rw [Polynomial.opucPerturbedPhiStar_eq_circleStar]
    exact Polynomial.circleStar_circleStar (Polynomial.degree_opucPerturbedPhi_le μ n a)
  conv_lhs => rw [← hstar]
  exact Polynomial.eval_circleStar_circle n (Polynomial.degree_opucPerturbedPhiStar_le μ n a) ξ

/-- Pointwise circle bound comparing `perturbedBlaschke μ n a ξ` and `perturbedPhase μ n a λ * ξ^n`
to the outer-normalized quotient `φ̃_n^*(λ) / φ̃_n^*(ξ) - 1`. -/
theorem norm_sq_perturbedBlaschke_sub_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a lam : ℂ} (ha : ‖a‖ < 1)
    (hlam : ‖lam‖ < 1) (ξ : Circle) :
    ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 ≤
      16 * ‖(opucPerturbedPhiStar μ n a).eval lam /
        (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 := by
  let P := opucPerturbedPhiStar μ n a
  have hPξ_ne : P.eval (ξ : ℂ) ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (by simp)
  have hPlam_ne : P.eval lam ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam.le
  let u : ℂ := P.eval lam / P.eval (ξ : ℂ)
  have hu_ne : u ≠ 0 := div_ne_zero hPlam_ne hPξ_ne
  have hb_norm : ‖perturbedBlaschke μ n a (ξ : ℂ)‖ = 1 := by
    rw [perturbedBlaschke_def, opucPerturbedPhi_eval_circle, norm_div, norm_mul, norm_pow,
      Circle.norm_coe, one_pow, one_mul, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hPξ_ne)]
  have hα_norm : ‖perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ = 1 := by
    rw [perturbedPhase_def, norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hPlam_ne), norm_pow, Circle.norm_coe, one_pow, one_mul]
  rcases lt_or_ge (1 / 4 : ℝ) (‖u - 1‖ ^ 2) with hlt | hle
  · have htri : ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ≤ 2 := by
      calc
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖
            ≤ ‖perturbedBlaschke μ n a (ξ : ℂ)‖ + ‖perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ :=
              norm_sub_le _ _
        _ = 2 := by rw [hb_norm, hα_norm]; norm_num
    have hsq : ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 ≤
        4 := by
      nlinarith [norm_nonneg
        (perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n)]
    linarith
  · have h_norm_eq : ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ =
        ‖starRingEnd ℂ u⁻¹ * u - 1‖ := by
      have hconj_eq : starRingEnd ℂ u⁻¹ =
          starRingEnd ℂ (P.eval (ξ : ℂ)) / starRingEnd ℂ (P.eval lam) := by
        dsimp [u]
        rw [inv_div, map_div₀]
      have hfact : starRingEnd ℂ u⁻¹ * u =
          starRingEnd ℂ (P.eval (ξ : ℂ)) / P.eval (ξ : ℂ) /
            (starRingEnd ℂ (P.eval lam) / P.eval lam) := by
        rw [hconj_eq]
        dsimp [u]
        field_simp [hPξ_ne, hPlam_ne]
      rw [perturbedBlaschke_def, perturbedPhase_def, opucPerturbedPhi_eval_circle]
      have h_mul : (ξ : ℂ) ^ n * starRingEnd ℂ (P.eval (ξ : ℂ)) / P.eval (ξ : ℂ) -
          starRingEnd ℂ (P.eval lam) / P.eval lam * (ξ : ℂ) ^ n =
          (ξ : ℂ) ^ n * (starRingEnd ℂ (P.eval lam) / P.eval lam) *
            (starRingEnd ℂ u⁻¹ * u - 1) := by
        rw [hfact]
        have hc_ne : starRingEnd ℂ (P.eval lam) ≠ 0 :=
          (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hPlam_ne
        field_simp [hPξ_ne, hPlam_ne, hc_ne]
      have hnorm_unit : ‖starRingEnd ℂ (P.eval lam) / P.eval lam‖ = 1 := by
        rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hPlam_ne)]
      calc
        ‖(ξ : ℂ) ^ n * starRingEnd ℂ (P.eval (ξ : ℂ)) / P.eval (ξ : ℂ) -
            starRingEnd ℂ (P.eval lam) / P.eval lam * (ξ : ℂ) ^ n‖
            = ‖(ξ : ℂ) ^ n * (starRingEnd ℂ (P.eval lam) / P.eval lam) *
                (starRingEnd ℂ u⁻¹ * u - 1)‖ := by rw [h_mul]
        _ = ‖(ξ : ℂ) ^ n‖ * ‖starRingEnd ℂ (P.eval lam) / P.eval lam‖ *
              ‖starRingEnd ℂ u⁻¹ * u - 1‖ := by rw [norm_mul, norm_mul]
        _ = ‖starRingEnd ℂ u⁻¹ * u - 1‖ := by
              rw [norm_pow, Circle.norm_coe, one_pow, hnorm_unit, one_mul, one_mul]
    have hu_sub_le : ‖u - 1‖ ≤ 1 / 2 := by
      have hsq : ‖u - 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg (u - 1)]
    have hu_ge : 1 / 2 ≤ ‖u‖ := by
      have h1 := norm_sub_norm_le 1 u
      rw [norm_one, norm_sub_rev] at h1
      linarith
    have hu_inv_le : ‖u⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hpos : (0 : ℝ) < ‖u‖ := by linarith
      exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
    have h_v_sub : ‖starRingEnd ℂ u⁻¹ - 1‖ ≤ 2 * ‖u - 1‖ := by
      have hconj : ‖starRingEnd ℂ u⁻¹ - 1‖ = ‖u⁻¹ - 1‖ := by
        simpa only [map_sub, map_one] using Complex.norm_conj (u⁻¹ - 1)
      have hid : u⁻¹ - 1 = u⁻¹ * (1 - u) := by field_simp [hu_ne]
      rw [hconj, hid, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hu_inv_le (norm_nonneg _)
    have h_split : starRingEnd ℂ u⁻¹ * u - 1 =
        starRingEnd ℂ u⁻¹ * (u - 1) + (starRingEnd ℂ u⁻¹ - 1) := by ring
    have hnorm_4 : ‖starRingEnd ℂ u⁻¹ * u - 1‖ ≤ 4 * ‖u - 1‖ := by
      rw [h_split]
      calc
        ‖starRingEnd ℂ u⁻¹ * (u - 1) + (starRingEnd ℂ u⁻¹ - 1)‖
            ≤ ‖starRingEnd ℂ u⁻¹ * (u - 1)‖ + ‖starRingEnd ℂ u⁻¹ - 1‖ := norm_add_le _ _
        _ = ‖u⁻¹‖ * ‖u - 1‖ + ‖starRingEnd ℂ u⁻¹ - 1‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ 2 * ‖u - 1‖ + 2 * ‖u - 1‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hu_inv_le (norm_nonneg _)) h_v_sub
        _ = 4 * ‖u - 1‖ := by ring
    rw [h_norm_eq]
    calc
      ‖starRingEnd ℂ u⁻¹ * u - 1‖ ^ 2 ≤ (4 * ‖u - 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_4 2
      _ = 16 * ‖u - 1‖ ^ 2 := by ring

/-- L² Poisson approximation bound for the perturbed Blaschke quotient: for `1 ≤ n`, `‖a‖ < 1`,
and `‖λ‖ < 1`,
`∫ ξ : Circle, ‖perturbedBlaschke μ n a ξ - perturbedPhase μ n a λ * ξ^n‖^2 P_λ(ξ) dm(ξ) ≤
  16 * (exp (szegoEntropy (perturbedWallMeasure μ n a) λ) - 1)`. -/
theorem integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn : 1 ≤ n) {a lam : ℂ} (ha : ‖a‖ < 1) (hlam : ‖lam‖ < 1) :
    ∫ ξ : Circle,
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤
      16 * (Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1) := by
  have hP_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → (opucPerturbedPhiStar μ n a).eval z ≠ 0 :=
    fun z hz ↦ Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hz
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) :=
    continuous_poissonKernel_circle hlam
  have hb_cont : Continuous (fun ξ : Circle ↦
      ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) := by
    have hb1 : Continuous (fun ξ : Circle ↦ perturbedBlaschke μ n a (ξ : ℂ)) :=
      ((opucPerturbedPhi μ n a).continuous.comp continuous_circle_coe).div
        ((opucPerturbedPhiStar μ n a).continuous.comp continuous_circle_coe)
        fun ξ ↦ hP_ne (ξ : ℂ) (Circle.norm_coe ξ).le
    have hb2 : Continuous (fun ξ : Circle ↦ perturbedPhase μ n a lam * (ξ : ℂ) ^ n) :=
      continuous_const.mul (continuous_circle_coe.pow n)
    exact ((hb1.sub hb2).norm).pow 2
  have hu_cont : Continuous (fun ξ : Circle ↦
      16 * (‖(opucPerturbedPhiStar μ n a).eval lam /
        (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ))) := by
    have hu1 : Continuous (fun ξ : Circle ↦
        (opucPerturbedPhiStar μ n a).eval lam / (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1) :=
      (continuous_const.div ((opucPerturbedPhiStar μ n a).continuous.comp continuous_circle_coe)
        fun ξ ↦ hP_ne (ξ : ℂ) (Circle.norm_coe ξ).le).sub continuous_const
    exact continuous_const.mul ((hu1.norm.pow 2).mul hker_cont)
  have hint_lhs : Integrable (fun ξ : Circle ↦
      ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
        poissonKernel 0 lam (ξ : ℂ)) circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure (hb_cont.mul hker_cont)
  have hint_rhs : Integrable (fun ξ : Circle ↦
      16 * (‖(opucPerturbedPhiStar μ n a).eval lam /
        (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)))
      circleLebesgueMeasure :=
    integrable_of_continuous_circle circleLebesgueMeasure hu_cont
  have hle_pt : ∀ ξ : Circle,
      ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
        poissonKernel 0 lam (ξ : ℂ) ≤
      16 * (‖(opucPerturbedPhiStar μ n a).eval lam /
        (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)) :=
    fun ξ ↦ by
      have hker_nn : 0 ≤ poissonKernel 0 lam (ξ : ℂ) :=
        TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hlam.le)
      calc
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
            poissonKernel 0 lam (ξ : ℂ)
            ≤ (16 * ‖(opucPerturbedPhiStar μ n a).eval lam /
                (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2) *
                poissonKernel 0 lam (ξ : ℂ) :=
              mul_le_mul_of_nonneg_right
                (norm_sq_perturbedBlaschke_sub_le hsupp hn ha hlam ξ) hker_nn
        _ = 16 * (‖(opucPerturbedPhiStar μ n a).eval lam /
                (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 *
                poissonKernel 0 lam (ξ : ℂ)) := by ring
  calc
    ∫ ξ : Circle,
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure
        ≤ ∫ ξ : Circle,
            16 * (‖(opucPerturbedPhiStar μ n a).eval lam /
              (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ))
            ∂circleLebesgueMeasure :=
          integral_mono hint_lhs hint_rhs hle_pt
    _ = 16 * (Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1) := by
          rw [integral_const_mul,
            integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel hsupp hn ha hlam]

/-- Non-vacuity witness on a non-Haar Szegő probability measure `μ = (1 + Re(ξ) / 2) dm` at
degree `n = 1` and spectral point `λ = 1 / 3`. -/
theorem nonvacuity_wall_bounds_nonHaar :
    let w : ℂ → ℝ := fun ξ ↦ 1 + ξ.re / 2
    let μ : Measure Circle := TauCeti.circleDensityMeasure w
    ∃ (_ : IsProbabilityMeasure μ), IsSzegoMeasure μ ∧
      let lam : ℂ := 1 / 3
      let a := perturbedWallParam μ 1 lam
      ‖a‖ < 1 ∧
      szegoEntropy (perturbedWallMeasure μ 1 a) lam ≤ szegoEntropy μ lam ∧
      ∫ ξ : Circle,
          ‖perturbedBlaschke μ 1 a (ξ : ℂ) - perturbedPhase μ 1 a lam * (ξ : ℂ) ^ 1‖ ^ 2 *
            poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤
        16 * (Real.exp (szegoEntropy (perturbedWallMeasure μ 1 a) lam) - 1) := by
  let w : ℂ → ℝ := fun ξ ↦ 1 + ξ.re / 2
  let μ : Measure Circle := TauCeti.circleDensityMeasure w
  have hw_cont : Continuous w := continuous_const.add (Complex.continuous_re.div_const 2)
  have hw_pos : ∀ ξ ∈ sphere (0 : ℂ) 1, 0 < w ξ := fun ξ hξ ↦ by
    have hre : -1 ≤ ξ.re := by
      have := Complex.abs_re_le_norm ξ
      rw [mem_sphere_zero_iff_norm.mp hξ] at this
      exact (abs_le.mp this).1
    dsimp [w]
    linarith
  have hμ_szego : IsSzegoMeasure μ := isSzegoMeasure_of_continuous_pos hw_cont hw_pos
  have hci : CircleIntegrable w 0 1 := hw_cont.continuousOn.circleIntegrable (by positivity)
  have hμ_fin : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_circleDensityMeasure hci
  have hμ_prob : IsProbabilityMeasure μ := by
    have huniv : μ Set.univ = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← Measure.real]
      have hint1 : ∫ _ : Circle, (1 : ℝ) ∂μ = 1 := by
        rw [TauCeti.integral_circleDensityMeasure
          (hw_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
          (fun z hz ↦ (hw_pos z hz).le) (fun _ ↦ (1 : ℝ))]
        have havg_re : Real.circleAverage (fun ζ : ℂ ↦ ζ.re) 0 1 = 0 := by
          have hid : DiffContOnCl ℂ (fun z : ℂ ↦ z) (ball 0 1) :=
            ⟨differentiableOn_id, continuousOn_id⟩
          have h_id_avg : Real.circleAverage (fun ζ : ℂ ↦ (ζ : ℂ)) 0 1 = 0 := by
            have hsmul : Set.EqOn (poissonKernel 0 0 • fun z : ℂ ↦ z) (fun z : ℂ ↦ z)
                (sphere (0 : ℂ) |1|) := fun z hz ↦ by
              rw [abs_one, mem_sphere_zero_iff_norm] at hz
              simp [poissonKernel_def, hz]
            rw [← Real.circleAverage_congr_sphere hsmul]
            exact hid.circleAverage_poissonKernel_smul (mem_ball_self zero_lt_one)
          have hre_z : Real.circleAverage (fun ζ : ℂ ↦ ζ.re) 0 1 =
              (Real.circleAverage (fun ζ : ℂ ↦ (ζ : ℂ)) 0 1).re := by
            rw [← integral_circleLebesgueMeasure_eq_circleAverage,
              ← integral_circleLebesgueMeasure_eq_circleAverage]
            have hintc : Integrable (fun ξ : Circle ↦ (ξ : ℂ)) circleLebesgueMeasure :=
              integrable_of_continuous_circle circleLebesgueMeasure continuous_circle_coe
            change _ = Complex.reCLM (∫ ξ : Circle, (ξ : ℂ) ∂circleLebesgueMeasure)
            rw [← Complex.reCLM.integral_comp_comm hintc]
            rfl
          rw [hre_z, h_id_avg, Complex.zero_re]
        have h1_avg : Real.circleAverage (fun ζ : ℂ ↦ (1 : ℝ) + ζ.re / 2) 0 1 = 1 := by
          have ha : Real.circleAverage (fun _ : ℂ ↦ (1 : ℝ)) 0 1 = 1 :=
            Real.circleAverage_const 1 0 1
          have hb : Real.circleAverage (fun ζ : ℂ ↦ ζ.re / 2) 0 1 = 0 := by
            have hdiv : (fun ζ : ℂ ↦ ζ.re / 2) = (1 / 2 : ℝ) • fun ζ : ℂ ↦ ζ.re := by
              ext ζ; simp [div_eq_inv_mul]
            rw [hdiv, Real.circleAverage_smul, havg_re, smul_zero]
          have hci_a : CircleIntegrable (fun _ : ℂ ↦ (1 : ℝ)) 0 1 :=
            continuousOn_const.circleIntegrable (by positivity)
          have hci_b : CircleIntegrable (fun ζ : ℂ ↦ ζ.re / 2) 0 1 :=
            (Complex.continuous_re.div_const 2).continuousOn.circleIntegrable (by positivity)
          exact (Real.circleAverage_add hci_a hci_b).trans (by rw [ha, hb, add_zero])
        simpa [w, smul_eq_mul, mul_one] using h1_avg
      have hint_eq : ∫ _ : Circle, (1 : ℝ) ∂μ = μ.real Set.univ := by simp
      rw [← hint_eq, hint1, ENNReal.ofReal_one]
    exact ⟨huniv⟩
  have hlam : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have ha : ‖perturbedWallParam μ 1 (1 / 3 : ℂ)‖ < 1 :=
    norm_perturbedWallParam_lt_one hμ_szego.infinite_support 1 hlam
  exact ⟨hμ_prob, hμ_szego, ha,
    szegoEntropy_perturbedWallMeasure_le hμ_szego le_rfl hlam,
    integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel
      hμ_szego.infinite_support le_rfl ha hlam⟩

end Papers.arxiv_2306_13722

end
