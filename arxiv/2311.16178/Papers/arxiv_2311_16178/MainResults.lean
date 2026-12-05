module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski, "On the
   difference of initial logarithmic coefficients for the class of univalent functions",
   arXiv:2311.16178, https://arxiv.org/abs/2311.16178v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16178.GrunskyReductions

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Bounds on Initial Logarithmic Coefficient Differences and Conjecture Reduction

This module completes the formalization of Section 2 of Milutin Obradović and Nikola Tuneski,
*"On the difference of initial logarithmic coefficients for the class of univalent functions"*,
`arXiv:2311.16178v1`, proved under standard Lean axioms:

1. **Initial logarithmic coefficient difference bounds**: combining the Grunsky
   reductions from `Papers.arxiv_2311_16178.GrunskyReductions` with the sharp compact-domain
   maxima from `Papers.arxiv_2311_16178.DomainOptimization` yields
   $|\gamma_3(f)| - |\gamma_2(f)| \le 1 / \sqrt{5}$ and
   $|\gamma_4(f)| - |\gamma_3(f)| \le 1 / \sqrt{7}$ for every $f \in \mathcal{S}$.
2. **Reduction of the Obradović–Tuneski conjecture** (`\begin{conj}` at the end of Section 2):
   establishing the cases $n = 3$ and $n = 4$ unconditionally reduces
   `Complex.LogCoeffDiffConjecture` to the remaining range $n \ge 5$.
3. **Intended-domain benchmarks and necessity of univalence**: concrete checks on the Koebe
   function (`Complex.koebeFun`), rotated Koebe functions (`Complex.rotatedKoebeFun`), and the
   odd Koebe function (`Complex.oddKoebeFun`, realizing the strictly positive difference
   $|\gamma_4| - |\gamma_3| = 1/4 < 1/\sqrt{7}$), together with normalized analytic polynomials
   $z + 2z^4$ and $z + 2z^5$ demonstrating failure of both inequalities without univalence.

## Main declarations

- `Papers.arxiv_2311_16178.norm_logCoeff_three_sub_two_le`
- `Papers.arxiv_2311_16178.norm_logCoeff_four_sub_three_le`
- `Papers.arxiv_2311_16178.theorem_one`
- `Papers.arxiv_2311_16178.logCoeffDiffConjecture_of_ge_five`
- `Papers.arxiv_2311_16178.logCoeffDiffConjecture_iff_ge_five`
- `Papers.arxiv_2311_16178.koebeFun_logCoeff_diff_witness`
- `Papers.arxiv_2311_16178.rotatedKoebeFun_logCoeff_diff_witness`
- `Papers.arxiv_2311_16178.oddKoebeFun_logCoeff_diff_witness`
- `Papers.arxiv_2311_16178.z_add_two_z_pow_four_witness`
- `Papers.arxiv_2311_16178.z_add_two_z_pow_five_witness`
- `Papers.arxiv_2311_16178.not_forall_isNormalizedAnalytic_logCoeff_four_sub_three_le`

## Source correspondence

- `main.tex`, lines 219–223 and 308–309,
  346–347: `norm_logCoeff_three_sub_two_le`, `norm_logCoeff_four_sub_three_le`, `theorem_one`.
- `main.tex`, lines 350–355 (`\begin{conj}`):
  `logCoeffDiffConjecture_of_ge_five`, `logCoeffDiffConjecture_iff_ge_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16178

open Complex

/-! ### Main bounds for normalized univalent functions -/

/-- Upper bound for $|\gamma_3(f)| - |\gamma_2(f)|$ on $\mathcal{S}$: for every
`f ∈ Complex.IsSchlicht`, `‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ 1 / Real.sqrt 5`. -/
theorem norm_logCoeff_three_sub_two_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ 1 / Real.sqrt 5 :=
  (norm_logCoeff_three_sub_two_le_phiFun hf).trans
    (phiFun_le_one_div_sqrt_five (norm_grunsky_pair_mem_phiDomain hf))

/-- Upper bound for $|\gamma_4(f)| - |\gamma_3(f)|$ on $\mathcal{S}$: for every
`f ∈ Complex.IsSchlicht`, `‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤ 1 / Real.sqrt 7`. -/
theorem norm_logCoeff_four_sub_three_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤ 1 / Real.sqrt 7 :=
  (norm_logCoeff_four_sub_three_le_psiFun hf).trans
    (psiFun_le_one_div_sqrt_seven (norm_grunsky_sq_pair_mem_psiDomain hf))

/-- Joint successive logarithmic coefficient difference estimate for `f ∈ Complex.IsSchlicht`:
`‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ 1 / Real.sqrt 5` and
`‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤ 1 / Real.sqrt 7`. -/
theorem theorem_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ 1 / Real.sqrt 5 ∧
      ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤ 1 / Real.sqrt 7 :=
  ⟨norm_logCoeff_three_sub_two_le hf, norm_logCoeff_four_sub_three_le hf⟩

/-! ### Reduction of the Obradović–Tuneski conjecture to `n ≥ 5` -/

/-- The open conjecture `Complex.LogCoeffDiffConjecture` holds as soon as the bound
$|\gamma_n(f)| - |\gamma_{n-1}(f)| \le 1 / \sqrt{2n - 1}$ is established for all
`f ∈ Complex.IsSchlicht` and all `n ≥ 5`. -/
theorem logCoeffDiffConjecture_of_ge_five
    (h : ∀ ⦃f : ℂ → ℂ⦄, IsSchlicht f → ∀ ⦃n : ℕ⦄, 5 ≤ n →
      ‖logCoeff f n‖ - ‖logCoeff f (n - 1)‖ ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1)) :
    LogCoeffDiffConjecture := by
  rw [logCoeffDiffConjecture_iff]
  intro f hf n hn
  rcases Nat.lt_trichotomy n 4 with hlt4 | rfl | hgt4
  · have hn3 : n = 3 := by omega
    subst hn3
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (2 * ((3 : ℕ) : ℝ) - 1 : ℝ) = 5 by norm_num]
    exact norm_logCoeff_three_sub_two_le hf
  · rw [show (4 - 1 : ℕ) = 3 by rfl, show (2 * ((4 : ℕ) : ℝ) - 1 : ℝ) = 7 by norm_num]
    exact norm_logCoeff_four_sub_three_le hf
  · exact h hf hgt4

/-- `Complex.LogCoeffDiffConjecture` is equivalent to its restriction to indices `n ≥ 5`, since
the cases `n = 3` and `n = 4` hold unconditionally for all `f ∈ Complex.IsSchlicht`. -/
theorem logCoeffDiffConjecture_iff_ge_five :
    LogCoeffDiffConjecture ↔
      ∀ ⦃f : ℂ → ℂ⦄, IsSchlicht f → ∀ ⦃n : ℕ⦄, 5 ≤ n →
        ‖logCoeff f n‖ - ‖logCoeff f (n - 1)‖ ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) :=
  ⟨fun hConj _ hf _ hn ↦ (logCoeffDiffConjecture_iff.mp hConj) hf (by omega),
    logCoeffDiffConjecture_of_ge_five⟩

/-! ### Intended-domain witnesses and non-univalent sharpness checks -/

/-- Non-degenerate intended-domain check on `Complex.koebeFun`: `koebeFun` is univalent on the
unit disc and has exact successive logarithmic coefficient differences `-1 / 6` and `-1 / 12`,
lying below `1 / Real.sqrt 5` and `1 / Real.sqrt 7`. -/
theorem koebeFun_logCoeff_diff_witness :
    IsSchlicht koebeFun ∧
      ‖logCoeff koebeFun 3‖ - ‖logCoeff koebeFun 2‖ = -(1 / 6 : ℝ) ∧
      ‖logCoeff koebeFun 4‖ - ‖logCoeff koebeFun 3‖ = -(1 / 12 : ℝ) ∧
      ‖logCoeff koebeFun 3‖ - ‖logCoeff koebeFun 2‖ ≤ 1 / Real.sqrt 5 ∧
      ‖logCoeff koebeFun 4‖ - ‖logCoeff koebeFun 3‖ ≤ 1 / Real.sqrt 7 := by
  have h2 : logCoeff koebeFun 2 = 1 / 2 := logCoeff_koebeFun (n := 2) (by norm_num)
  have h3 : logCoeff koebeFun 3 = 1 / 3 := logCoeff_koebeFun (n := 3) (by norm_num)
  have h4 : logCoeff koebeFun 4 = 1 / 4 := logCoeff_koebeFun (n := 4) (by norm_num)
  refine ⟨isSchlicht_koebeFun, ?_, ?_, theorem_one isSchlicht_koebeFun⟩
  · rw [h3, h2]; norm_num
  · rw [h4, h3]; norm_num

/-- Non-degenerate intended-domain check across all rotated Koebe functions
`Complex.rotatedKoebeFun θ`: each `rotatedKoebeFun θ` belongs to `Complex.IsSchlicht` and
realizes exact differences `-1 / 6` and `-1 / 12`, strictly satisfying both bounds. -/
theorem rotatedKoebeFun_logCoeff_diff_witness (θ : ℝ) :
    IsSchlicht (rotatedKoebeFun θ) ∧
      ‖logCoeff (rotatedKoebeFun θ) 3‖ - ‖logCoeff (rotatedKoebeFun θ) 2‖ = -(1 / 6 : ℝ) ∧
      ‖logCoeff (rotatedKoebeFun θ) 4‖ - ‖logCoeff (rotatedKoebeFun θ) 3‖ = -(1 / 12 : ℝ) ∧
      ‖logCoeff (rotatedKoebeFun θ) 3‖ - ‖logCoeff (rotatedKoebeFun θ) 2‖ ≤ 1 / Real.sqrt 5 ∧
      ‖logCoeff (rotatedKoebeFun θ) 4‖ - ‖logCoeff (rotatedKoebeFun θ) 3‖ ≤ 1 / Real.sqrt 7 := by
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖logCoeff (rotatedKoebeFun θ) n‖ = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    rw [logCoeff_rotatedKoebeFun θ hn, norm_div, Complex.norm_natCast]
    have hexp : ‖Complex.exp ((n : ℂ) * θ * I)‖ = 1 := by
      rw [show (n : ℂ) * θ * I = (((n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I ((n : ℝ) * θ)
    rw [hexp]
  have h2 := hnorm 2 (by norm_num)
  have h3 := hnorm 3 (by norm_num)
  have h4 := hnorm 4 (by norm_num)
  norm_num at h2 h3 h4
  refine ⟨isSchlicht_rotatedKoebeFun θ, ?_, ?_, theorem_one (isSchlicht_rotatedKoebeFun θ)⟩
  · rw [h3, h2]; norm_num
  · rw [h4, h3]; norm_num

/-- Non-degenerate intended-domain check on `Complex.oddKoebeFun`: `oddKoebeFun` belongs to
`Complex.IsSchlicht` and attains a strictly positive difference
`‖logCoeff oddKoebeFun 4‖ - ‖logCoeff oddKoebeFun 3‖ = 1 / 4`, strictly below `1 / Real.sqrt 7`. -/
theorem oddKoebeFun_logCoeff_diff_witness :
    IsSchlicht oddKoebeFun ∧
      ‖logCoeff oddKoebeFun 3‖ - ‖logCoeff oddKoebeFun 2‖ = -(1 / 2 : ℝ) ∧
      ‖logCoeff oddKoebeFun 4‖ - ‖logCoeff oddKoebeFun 3‖ = 1 / 4 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt 7 ∧
      ‖logCoeff oddKoebeFun 3‖ - ‖logCoeff oddKoebeFun 2‖ ≤ 1 / Real.sqrt 5 ∧
      ‖logCoeff oddKoebeFun 4‖ - ‖logCoeff oddKoebeFun 3‖ ≤ 1 / Real.sqrt 7 := by
  have h2 : logCoeff oddKoebeFun 2 = 1 / 2 := by
    simpa using logCoeff_oddKoebeFun_two_mul (k := 1) (by norm_num)
  have h3 : logCoeff oddKoebeFun 3 = 0 := logCoeff_oddKoebeFun_two_mul_add_one 1
  have hodd43 := norm_logCoeff_oddKoebeFun_four_sub_three
  refine ⟨isSchlicht_oddKoebeFun, ?_, hodd43.1, hodd43.2, theorem_one isSchlicht_oddKoebeFun⟩
  rw [h3, h2]
  norm_num

/-- Non-univalent normalized analytic polynomial $f(z) = z + 2z^4 \in \mathcal{A}$ violates the
first bound $|\gamma_3| - |\gamma_2| \le 1 / \sqrt{5}$, attaining value $1 > 1 / \sqrt{5}$. -/
theorem z_add_two_z_pow_four_witness :
    let f : ℂ → ℂ := fun z ↦ z + 2 * z ^ 4
    IsNormalizedAnalytic f ∧
      ‖logCoeff f 3‖ - ‖logCoeff f 2‖ = 1 ∧
      1 / Real.sqrt 5 < ‖logCoeff f 3‖ - ‖logCoeff f 2‖ := by
  intro f
  have hd1 : ∀ z : ℂ, HasDerivAt f (1 + 8 * z ^ 3) z := fun z ↦
    ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 4 z).const_mul 2)).congr_deriv
      (by push_cast; ring)
  have hf1 : deriv f = fun z : ℂ ↦ 1 + 8 * z ^ 3 := funext fun z ↦ (hd1 z).deriv
  have hd2 : ∀ z : ℂ, HasDerivAt (deriv f) (24 * z ^ 2) z := fun z ↦ by
    rw [hf1]
    exact ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_pow 3 z).const_mul 8)).congr_deriv
      (by push_cast; ring)
  have hf2 : deriv (deriv f) = fun z : ℂ ↦ 24 * z ^ 2 := funext fun z ↦ (hd2 z).deriv
  have hd3 : ∀ z : ℂ, HasDerivAt (deriv (deriv f)) (48 * z) z := fun z ↦ by
    rw [hf2]
    exact ((hasDerivAt_pow 2 z).const_mul 24).congr_deriv (by push_cast; ring)
  have hf3 : deriv (deriv (deriv f)) = fun z : ℂ ↦ 48 * z := funext fun z ↦ (hd3 z).deriv
  have hd4 : HasDerivAt (deriv (deriv (deriv f))) 48 0 := by
    rw [hf3]
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (48 : ℂ)
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt, by simp [f],
        by rw [hf1]; norm_num⟩
  have hid2 : iteratedDeriv 2 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf2]; norm_num
  have hid3 : iteratedDeriv 3 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hf3]; norm_num
  have hid4 : iteratedDeriv 4 f 0 = 48 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd4.deriv]
  have hdiff : ‖logCoeff f 3‖ - ‖logCoeff f 2‖ = 1 := by
    rw [hf_norm.logCoeff_three_eq_iteratedDeriv, hf_norm.logCoeff_two, hid2, hid3, hid4]
    norm_num
  have hgt : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlt : 1 / Real.sqrt 5 < 1 := (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
  exact ⟨hf_norm, hdiff, hdiff ▸ hlt⟩

/-- Non-univalent normalized analytic polynomial $g(z) = z + 2z^5 \in \mathcal{A}$ violates the
second bound $|\gamma_4| - |\gamma_3| \le 1 / \sqrt{7}$, attaining value $1 > 1 / \sqrt{7}$. -/
theorem z_add_two_z_pow_five_witness :
    let g : ℂ → ℂ := fun z ↦ z + 2 * z ^ 5
    IsNormalizedAnalytic g ∧
      ‖logCoeff g 4‖ - ‖logCoeff g 3‖ = 1 ∧
      1 / Real.sqrt 7 < ‖logCoeff g 4‖ - ‖logCoeff g 3‖ := by
  intro g
  have hd1 : ∀ z : ℂ, HasDerivAt g (1 + 10 * z ^ 4) z := fun z ↦
    ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 5 z).const_mul 2)).congr_deriv
      (by push_cast; ring)
  have hg1 : deriv g = fun z : ℂ ↦ 1 + 10 * z ^ 4 := funext fun z ↦ (hd1 z).deriv
  have hd2 : ∀ z : ℂ, HasDerivAt (deriv g) (40 * z ^ 3) z := fun z ↦ by
    rw [hg1]
    exact ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_pow 4 z).const_mul 10)).congr_deriv
      (by push_cast; ring)
  have hg2 : deriv (deriv g) = fun z : ℂ ↦ 40 * z ^ 3 := funext fun z ↦ (hd2 z).deriv
  have hd3 : ∀ z : ℂ, HasDerivAt (deriv (deriv g)) (120 * z ^ 2) z := fun z ↦ by
    rw [hg2]
    exact ((hasDerivAt_pow 3 z).const_mul 40).congr_deriv (by push_cast; ring)
  have hg3 : deriv (deriv (deriv g)) = fun z : ℂ ↦ 120 * z ^ 2 := funext fun z ↦ (hd3 z).deriv
  have hd4 : ∀ z : ℂ, HasDerivAt (deriv (deriv (deriv g))) (240 * z) z := fun z ↦ by
    rw [hg3]
    exact ((hasDerivAt_pow 2 z).const_mul 120).congr_deriv (by push_cast; ring)
  have hg4 : deriv (deriv (deriv (deriv g))) = fun z : ℂ ↦ 240 * z :=
    funext fun z ↦ (hd4 z).deriv
  have hd5 : HasDerivAt (deriv (deriv (deriv (deriv g)))) 240 0 := by
    rw [hg4]
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (240 : ℂ)
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt, by simp [g],
        by rw [hg1]; norm_num⟩
  have hid2 : iteratedDeriv 2 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg2]; norm_num
  have hid3 : iteratedDeriv 3 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hg3]; norm_num
  have hid4 : iteratedDeriv 4 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hg4]
    norm_num
  have hid5 : iteratedDeriv 5 g 0 = 240 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd5.deriv]
  have hdiff : ‖logCoeff g 4‖ - ‖logCoeff g 3‖ = 1 := by
    rw [hg_norm.logCoeff_four, hg_norm.logCoeff_three_eq_iteratedDeriv,
      hid2, hid3, hid4, hid5]
    norm_num
  have hgt : 1 < Real.sqrt 7 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlt : 1 / Real.sqrt 7 < 1 := (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
  exact ⟨hg_norm, hdiff, hdiff ▸ hlt⟩

/-- Univalence cannot be dropped in the second inequality: on the ambient normalized analytic
class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`), `‖logCoeff f 4‖ - ‖logCoeff f 3‖` can
exceed `1 / Real.sqrt 7`. -/
theorem not_forall_isNormalizedAnalytic_logCoeff_four_sub_three_le :
    ¬ ∀ f : ℂ → ℂ, IsNormalizedAnalytic f →
      ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤ 1 / Real.sqrt 7 := by
  intro hall
  rcases z_add_two_z_pow_five_witness with ⟨hg_norm, -, hgt⟩
  linarith [hall _ hg_norm]

end Papers.arxiv_2311_16178

end
