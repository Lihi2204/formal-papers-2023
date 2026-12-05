module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Uday Narayan Ghosh,
   Snehalata Nasipuri, M. Ruhul Amin, "Nonextensive Effect on the Lump Soliton Structures in
   Dusty Plasma", arXiv:2310.03329 (v1), https://arxiv.org/abs/2310.03329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_03329.GoverningModel
public import Papers.arxiv_2310_03329.DispersionAndRPT

import PaperLib.Analysis.PDE.KadomtsevPetviashvili
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Formal Counterexamples to Compiled Errata in `arXiv:2310.03329v1`

This module formalizes compiling counterexamples and exact corrections for the mathematical
discrepancies identified in `ruhul-amin-3-10-23.tex` (`v1`):

1. **Section 3, line 117 (`\beta` missing `n_{e0}`)**: The compiled definition
   `\beta = (4 \pi e^2 / T_e) r_g^2` omits the unperturbed electron density `n_{e0}`, failing to
   equal `(r_g / \lambda_e)^2` or normalize Poisson's equation Eq. (2.3) to Eq. (3.3)
   whenever `n_{e0} \neq 1` (`erratum1_printedBeta_ne_trueBeta`).
2. **Section 4, Eq. (4.7), line 149 (extra `+ 1` on `k_z^2` in the dispersion relation)**:
   The low-frequency (`\omega^2 \ll 1`) limit of the $5 \times 5$ determinant in lines 138–145
   yields
   `\omega^2 [a_1/\delta_1 + (1 + 1/(\beta\delta_1)) k_x^2 + (1/(\beta\delta_1)) k_z^2] = k_z^2`,
   differing from Eq. (4.7) by `k_z^2 \neq 0`
   (`erratum2_printedDispersion_ne_trueDispersion`).
3. **Section 5, line 313 (`C = -V/2` sign error)**: Whereas Eq. (4.21) (line 197) and
   line 199 define `C = V / 2 > 0` for the KP-I equation (`\sigma = 1`), line 313 prints
   `C = -V / 2 < 0`, rendering `C^{1/2}` non-real in Eqs. (5.12)–(5.27) and
   flipping KP-I to KP-II (`erratum3_line313_negC_nonreal_sqrt`).
4. **Section 6, line 424 (Set 2 lump amplitude monotonicity in `q`)**: For Set 2 with `\beta = 0.2`,
   `\delta_1 = 1.005`, the exact peak amplitude `\phi(0, 0, 0) = 18 B^{1/3} / A` strictly
   decreases with `q` across `q \in \{1.05, 1.45, 1.85\}`, refuting the prose claim on line 424
   that Figure 4 increases with `q` (`erratum4_set2_amplitude_strictly_decreasing`).
5. **Section 4.1, Eq. (4.21), line 197 (transverse term `- C \partial_\chi^2 \phi_1` vs
   `+ C \partial_\chi^2 \phi_1`)**: Under the stretched system Eqs. (4.16)–(4.20),
   `O(\epsilon^4)` of `x`-momentum (Eq. (4.17)) gives
   `-V \partial_\xi v_{x1} + \partial_\chi \phi_1 = 0`, which upon elimination yields
   `+ C \partial_\chi^2 \phi_1 = 0` (`KP-II`) rather than the printed
   `- C \partial_\chi^2 \phi_1 = 0` (`KP-I`, `erratum5_kp_transverse_sign`).
-/

public section

namespace Papers.arxiv_2310_03329

/-! ### Erratum 1: Missing `n_{e0}` Factor in `β` (Section 3, Line 117) -/

/-- The formula `4 π e² r_g² / T_e` printed on line 117 of `ruhul-amin-3-10-23.tex` (omitting
the equilibrium electron density `n_{e0}`). -/
noncomputable def printedBetaFormula (P : PlasmaConstants) : ℝ :=
  4 * Real.pi * P.e ^ 2 * P.ionGyroradius ^ 2 / P.T_e

/-- The exact dimensionless parameter `(r_g / λ_e)² = 4 π n_{e0} e² r_g² / T_e` required by the
dimensional Poisson normalization Eq. (2.3) → Eq. (3.3). -/
noncomputable def exactBetaFormula (P : PlasmaConstants) : ℝ :=
  4 * Real.pi * P.n_e0 * P.e ^ 2 * P.ionGyroradius ^ 2 / P.T_e

/-- Whenever `n_{e0} ≠ 1`, the printed formula `4 π e² r_g² / T_e` disagrees with the true
dimensionless ratio `β = 4 π n_{e0} e² r_g² / T_e` required to normalize Poisson's equation
Eq. (2.3) into Eq. (3.3). -/
theorem erratum1_printedBeta_ne_trueBeta (P : PlasmaConstants) (hne : P.n_e0 ≠ 1) :
    printedBetaFormula P ≠ exactBetaFormula P := by
  have hrel : exactBetaFormula P = P.n_e0 * printedBetaFormula P := by
    unfold exactBetaFormula printedBetaFormula
    ring
  have hpos : 0 < printedBetaFormula P := by
    unfold printedBetaFormula
    refine div_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos P.he))
      (sq_pos_of_pos P.ionGyroradius_pos)) P.hT_e
  intro h
  rw [hrel] at h
  have : (1 - P.n_e0) * printedBetaFormula P = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h2
  · exact hne (by linarith)
  · exact hpos.ne' h2

/-- Explicit `PlasmaConstants` witness with `n_{e0} = 2 ≠ 1` illustrating Erratum 1. -/
noncomputable def erratum1Witness : PlasmaConstants where
  e := 1
  m_i := 1
  B_0 := 1
  c := 1
  T_e := 1
  n_e0 := 2
  n_i0 := 3
  z_d := 1
  n_d0 := 1
  he := by norm_num
  hm_i := by norm_num
  hB_0 := by norm_num
  hc := by norm_num
  hT_e := by norm_num
  hn_e0 := by norm_num
  hn_i0 := by norm_num
  hz_d := by norm_num
  hn_d0 := by norm_num
  quasiNeutral := by norm_num

theorem erratum1_concrete_counterexample :
    printedBetaFormula erratum1Witness ≠ exactBetaFormula erratum1Witness :=
  erratum1_printedBeta_ne_trueBeta erratum1Witness (by norm_num [erratum1Witness])

/-! ### Erratum 2: Extra `+ 1` on `k_z²` in Dispersion Relation (Eq. (4.7), Line 149) -/

/-- Exact low-frequency (`ω² ≪ 1`) dispersion bracket
`a₁/δ₁ + (1 + 1/(β δ₁)) k_x² + (1/(β δ₁)) k_z²` from lines 138–145. -/
noncomputable def exactLowFreqDispersionBracket (P : NormalizedPlasmaParams) (k_x k_z : ℝ) : ℝ :=
  tsallisCoeffA1 P.q / P.δ₁ + (1 + 1 / (P.β * P.δ₁)) * k_x ^ 2 + (1 / (P.β * P.δ₁)) * k_z ^ 2

/-- Printed dispersion bracket `a₁/δ₁ + (1 + 1/(β δ₁)) k_x² + (1 + 1/(β δ₁)) k_z²` in
Eq. (4.7) (line 149). -/
noncomputable def printedDispersionBracket (P : NormalizedPlasmaParams) (k_x k_z : ℝ) : ℝ :=
  tsallisCoeffA1 P.q / P.δ₁ + (1 + 1 / (P.β * P.δ₁)) * k_x ^ 2 +
    (1 + 1 / (P.β * P.δ₁)) * k_z ^ 2

/-- For every valid parameter tuple `P` and every oblique or parallel mode `k_z ≠ 0`, the printed
dispersion bracket exceeds the exact low-frequency bracket by `k_z² > 0`, and the squared
frequencies `k_z² / bracket` are strictly unequal. -/
theorem erratum2_printedDispersion_ne_trueDispersion (P : NormalizedPlasmaParams)
    (k_x k_z : ℝ) (hkz : k_z ≠ 0) :
    printedDispersionBracket P k_x k_z - exactLowFreqDispersionBracket P k_x k_z = k_z ^ 2 ∧
      k_z ^ 2 / printedDispersionBracket P k_x k_z ≠
        k_z ^ 2 / exactLowFreqDispersionBracket P k_x k_z := by
  have hdiff :
      printedDispersionBracket P k_x k_z - exactLowFreqDispersionBracket P k_x k_z = k_z ^ 2 := by
    unfold printedDispersionBracket exactLowFreqDispersionBracket
    ring
  have ha1 : 0 < tsallisCoeffA1 P.q / P.δ₁ := div_pos (tsallisCoeffA1_pos P.hq) P.hδ₁
  have hβδ : 0 < P.β * P.δ₁ := mul_pos P.hβ P.hδ₁
  have h1 : 0 ≤ (1 + 1 / (P.β * P.δ₁)) * k_x ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg k_x)
  have h2 : 0 ≤ (1 / (P.β * P.δ₁)) * k_z ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg k_z)
  have hexact_pos : 0 < exactLowFreqDispersionBracket P k_x k_z := by
    unfold exactLowFreqDispersionBracket
    linarith
  have hkz_sq_pos : 0 < k_z ^ 2 := sq_pos_of_ne_zero hkz
  have hprint_pos : 0 < printedDispersionBracket P k_x k_z := by linarith
  refine ⟨hdiff, ?_⟩
  intro hEq
  rw [div_eq_div_iff hprint_pos.ne' hexact_pos.ne'] at hEq
  have : k_z ^ 2 * (printedDispersionBracket P k_x k_z -
      exactLowFreqDispersionBracket P k_x k_z) = 0 := by linarith
  rw [hdiff] at this
  exact (mul_pos hkz_sq_pos hkz_sq_pos).ne' this

/-! ### Erratum 3: Sign Error `C = -V/2` on Line 313 -/

/-- For every `P : NormalizedPlasmaParams`, the phase velocity `V = √(δ₁ / a₁)` is strictly
positive, so the coefficient `C = -V/2` printed on line 313 is strictly negative and admits no
real square root `C^{1/2}` (unlike `C = V/2 > 0` on line 199). -/
theorem erratum3_line313_negC_nonreal_sqrt (P : NormalizedPlasmaParams) :
    let V := Real.sqrt (P.δ₁ / tsallisCoeffA1 P.q)
    0 < V / 2 ∧ -V / 2 < 0 ∧ ∀ r : ℝ, r ^ 2 ≠ -V / 2 := by
  intro V
  have hV : 0 < V := Real.sqrt_pos.mpr (div_pos P.hδ₁ (tsallisCoeffA1_pos P.hq))
  refine ⟨by linarith, by linarith, fun r hr ↦ ?_⟩
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  linarith

/-! ### Erratum 4: Set 2 Peak Amplitude Strictly Decreases with `q` (Section 6, Line 424) -/

/-- Exact peak amplitude `\phi(0, 0, 0) = 18 B^{1/3} / A` of the Set 2 lump soliton (Eq. (5.23),
line 352) expressed directly in terms of `(q, β, δ₁)`. -/
noncomputable def set2ExactPeakAmplitude (q β δ₁ : ℝ) : ℝ :=
  36 * (2 * δ₁) ^ ((2 : ℝ) / 3) / (β ^ ((1 : ℝ) / 3) * ((3 + δ₁) * q + 3 * (1 - δ₁)))

/-- Algebraic identity equating the prefactor `48 * (6 B^{1/3} / A) * (16 / 16²)` of
Eq. (5.23) at `(\xi, \chi, \tau) = (0, 0, 0)` with `set2ExactPeakAmplitude q β δ₁`. -/
theorem set2_origin_value_eq_exactPeak (q β δ₁ : ℝ) (hq : -1 < q) (hβ : 0 < β) (hδ₁ : 0 < δ₁) :
    let a₁ := (q + 1) / 2
    let b₁ := (q + 1) * (3 - q) / 8
    let V := Real.sqrt (δ₁ / a₁)
    let A := (-2 * b₁ * V ^ 2 + 3 * a₁) / (2 * a₁ * V)
    let B := V / (2 * a₁ * β)
    48 * (6 * B ^ ((1 : ℝ) / 3) / A) * (16 / 16 ^ 2) = set2ExactPeakAmplitude q β δ₁ := by
  intro a₁ b₁ V A B
  have hq1 : 0 < q + 1 := by linarith
  have ha1 : 0 < a₁ := by unfold a₁; linarith
  have hV_sq : V ^ 2 = δ₁ / a₁ := Real.sq_sqrt (div_nonneg hδ₁.le ha1.le)
  have hV_pos : 0 < V := Real.sqrt_pos.mpr (div_pos hδ₁ ha1)
  have hA_simp : A = ((3 + δ₁) * q + 3 * (1 - δ₁)) / (2 * (q + 1) * V) := by
    change (-2 * b₁ * V ^ 2 + 3 * a₁) / (2 * a₁ * V) = _
    rw [hV_sq]
    unfold a₁ b₁
    field_simp [ha1.ne', hV_pos.ne', hq1.ne']
    ring
  have hB_simp : B = V / ((q + 1) * β) := by
    change V / (2 * a₁ * β) = _
    unfold a₁
    ring
  have hV_eq_rpow : V = (δ₁ / ((q + 1) / 2)) ^ ((1 : ℝ) / 2) := by
    change Real.sqrt (δ₁ / ((q + 1) / 2)) = _
    rw [Real.sqrt_eq_rpow]
  have h2δ1_nonneg : 0 ≤ 2 * δ₁ := by positivity
  have hq1_rpow_ne : (q + 1) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq1 _).ne'
  have hβ_rpow_ne : β ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hB_rpow : B ^ ((1 : ℝ) / 3) =
      (2 * δ₁) ^ ((1 : ℝ) / 6) / ((q + 1) ^ ((1 : ℝ) / 2) * β ^ ((1 : ℝ) / 3)) := by
    rw [hB_simp, hV_eq_rpow]
    have hdiv1 : δ₁ / ((q + 1) / 2) = (2 * δ₁) / (q + 1) := by field_simp
    rw [hdiv1, Real.div_rpow h2δ1_nonneg hq1.le]
    have hdiv2 : (2 * δ₁) ^ ((1 : ℝ) / 2) / (q + 1) ^ ((1 : ℝ) / 2) / ((q + 1) * β) =
        (2 * δ₁) ^ ((1 : ℝ) / 2) / ((q + 1) ^ ((3 : ℝ) / 2) * β) := by
      have h32 : (q + 1) ^ ((3 : ℝ) / 2) = (q + 1) ^ ((1 : ℝ) / 2) * (q + 1) := by
        have : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
        rw [this, Real.rpow_add hq1, Real.rpow_one]
      rw [h32]
      field_simp [hq1_rpow_ne, hq1.ne', hβ.ne']
    rw [hdiv2, Real.div_rpow (Real.rpow_nonneg h2δ1_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hq1.le _) hβ.le),
      Real.mul_rpow (Real.rpow_nonneg hq1.le _) hβ.le,
      ← Real.rpow_mul h2δ1_nonneg, ← Real.rpow_mul hq1.le]
    norm_num
  have hV_rpow2 : V = (2 * δ₁) ^ ((1 : ℝ) / 2) / (q + 1) ^ ((1 : ℝ) / 2) := by
    rw [hV_eq_rpow]
    have hdiv1 : δ₁ / ((q + 1) / 2) = (2 * δ₁) / (q + 1) := by field_simp
    rw [hdiv1, Real.div_rpow h2δ1_nonneg hq1.le]
  have h2δ1_pow : (2 * δ₁) ^ ((1 : ℝ) / 6) * (2 * δ₁) ^ ((1 : ℝ) / 2) =
      (2 * δ₁) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hq1_sq : ((q + 1) ^ ((1 : ℝ) / 2)) ^ 2 = q + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq1.le]
    norm_num
  rw [hA_simp, hB_rpow, hV_rpow2]
  unfold set2ExactPeakAmplitude
  calc
    48 * (6 * ((2 * δ₁) ^ ((1 : ℝ) / 6) / ((q + 1) ^ ((1 : ℝ) / 2) * β ^ ((1 : ℝ) / 3))) /
        (((3 + δ₁) * q + 3 * (1 - δ₁)) /
          (2 * (q + 1) * ((2 * δ₁) ^ ((1 : ℝ) / 2) / (q + 1) ^ ((1 : ℝ) / 2))))) * (16 / 16 ^ 2)
      = 36 * (q + 1) * ((2 * δ₁) ^ ((1 : ℝ) / 6) * (2 * δ₁) ^ ((1 : ℝ) / 2)) /
          (((q + 1) ^ ((1 : ℝ) / 2)) ^ 2 * β ^ ((1 : ℝ) / 3) * ((3 + δ₁) * q + 3 * (1 - δ₁))) := by
        field_simp [hq1_rpow_ne, hβ_rpow_ne, hq1.ne']
        ring
    _ = 36 * (2 * δ₁) ^ ((2 : ℝ) / 3) /
          (β ^ ((1 : ℝ) / 3) * ((3 + δ₁) * q + 3 * (1 - δ₁))) := by
        rw [h2δ1_pow, hq1_sq]
        field_simp [hq1.ne', hβ_rpow_ne]

/-- For Figure 4's fixed plasma parameters `β = 0.2` and `δ₁ = 1.005`, the Set 2 lump soliton
peak amplitude is strictly decreasing in `q` on `(3(δ₁ - 1)/(3 + δ₁), ∞)` and satisfies
`φ(q = 1.85) < φ(q = 1.45) < φ(q = 1.05)`, refuting line 424's claim that the amplitude increases
with `q`. -/
theorem erratum4_set2_amplitude_strictly_decreasing :
    StrictAntiOn (fun q ↦ set2ExactPeakAmplitude q (1 / 5) (1005 / 1000))
      {q : ℝ | 3 * ((1005 / 1000 : ℝ) - 1) / (3 + (1005 / 1000 : ℝ)) < q} ∧
      set2ExactPeakAmplitude (185 / 100) (1 / 5) (1005 / 1000) <
        set2ExactPeakAmplitude (145 / 100) (1 / 5) (1005 / 1000) ∧
      set2ExactPeakAmplitude (145 / 100) (1 / 5) (1005 / 1000) <
        set2ExactPeakAmplitude (105 / 100) (1 / 5) (1005 / 1000) := by
  have hnum : 0 < 36 * (2 * (1005 / 1000 : ℝ)) ^ ((2 : ℝ) / 3) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hβ_rpow : 0 < ((1 / 5 : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hanti : StrictAntiOn (fun q ↦ set2ExactPeakAmplitude q (1 / 5) (1005 / 1000))
      {q : ℝ | 3 * ((1005 / 1000 : ℝ) - 1) / (3 + (1005 / 1000 : ℝ)) < q} := by
    intro q₁ hq₁ q₂ hq₂ hlt
    simp only [Set.mem_ofPred_eq] at hq₁ hq₂
    unfold set2ExactPeakAmplitude
    have hd1 : 0 < ((1 / 5 : ℝ)) ^ ((1 : ℝ) / 3) *
        ((3 + (1005 / 1000 : ℝ)) * q₁ + 3 * (1 - (1005 / 1000 : ℝ))) :=
      mul_pos hβ_rpow (by linarith)
    have hd2 : 0 < ((1 / 5 : ℝ)) ^ ((1 : ℝ) / 3) *
        ((3 + (1005 / 1000 : ℝ)) * q₂ + 3 * (1 - (1005 / 1000 : ℝ))) :=
      mul_pos hβ_rpow (by linarith)
    rw [div_lt_div_iff₀ hd2 hd1]
    refine mul_lt_mul_of_pos_left ?_ hnum
    exact mul_lt_mul_of_pos_left (by linarith) hβ_rpow
  refine ⟨hanti, ?_, ?_⟩
  · exact hanti (by simp; norm_num) (by simp; norm_num) (by norm_num)
  · exact hanti (by simp; norm_num) (by simp; norm_num) (by norm_num)

/-! ### Erratum 5: Transverse Term Sign in Eq. (4.21), Line 197 -/

/-- Whenever `φ₁` solves the PDE `unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (-kpCoeffC P) φ₁ = 0`
(`+ C ∂_χ² φ₁ = 0`) derived from the stretched system Eqs. (4.16)–(4.20), the printed
Eq. (4.21) (line 197) residual `unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (kpCoeffC P) φ₁`
equals `-V ∂_χ² φ₁`, which is strictly nonzero whenever `∂_χ² φ₁ ≠ 0` (witnessed explicitly at
`τ = 0` by `φ₁(ξ, χ, τ) = χ² - 2 C ξ τ`). -/
theorem erratum5_kp_transverse_sign (P : NormalizedPlasmaParams) :
    (∀ (φ₁ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ),
      unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (-kpCoeffC P) φ₁ ξ χ τ = 0 →
      unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (kpCoeffC P) φ₁ ξ χ τ =
        -kpPhaseVelocity P * KadomtsevPetviashvili.partialChi
          (KadomtsevPetviashvili.partialChi φ₁) ξ χ τ) ∧
    (let φ₁ : ℝ → ℝ → ℝ → ℝ := fun ξ χ τ ↦ χ ^ 2 - 2 * kpCoeffC P * ξ * τ
     ∀ ξ χ : ℝ,
       unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (-kpCoeffC P) φ₁ ξ χ 0 = 0 ∧
       unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (kpCoeffC P) φ₁ ξ χ 0 ≠ 0) := by
  refine ⟨fun φ₁ ξ χ τ hsol ↦ ?_, ?_⟩
  · simp only [unscaledKpResidual_apply] at hsol ⊢
    rw [show kpCoeffC P = kpPhaseVelocity P / 2 from rfl] at hsol ⊢
    linarith
  · intro φ₁ ξ χ
    have h_tau : ∀ a b, KadomtsevPetviashvili.partialTau φ₁ a b 0 = -2 * kpCoeffC P * a := by
      intro a b
      rw [KadomtsevPetviashvili.partialTau_apply]
      have hd : HasDerivAt (fun t : ℝ ↦ b ^ 2 - 2 * kpCoeffC P * a * t)
          (-2 * kpCoeffC P * a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * kpCoeffC P * a)).const_sub (b ^ 2)
      exact hd.deriv
    have h_xi0 : ∀ a b, KadomtsevPetviashvili.partialXi φ₁ a b 0 = 0 := by
      intro a b
      rw [KadomtsevPetviashvili.partialXi_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ b ^ 2 - 2 * kpCoeffC P * s * 0) 0 a := by
        simpa using (hasDerivAt_const a (b ^ 2))
      exact hd.deriv
    have h_xi2 : ∀ a b, KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi φ₁) a b 0 = 0 := by
      intro a b
      rw [KadomtsevPetviashvili.partialXi_apply,
        show (fun s ↦ KadomtsevPetviashvili.partialXi φ₁ s b 0) = fun _ ↦ (0 : ℝ) from
          funext fun s ↦ h_xi0 s b]
      exact (hasDerivAt_const a (0 : ℝ)).deriv
    have h_xi3 : ∀ a b, KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ₁)) a b 0 = 0 := by
      intro a b
      rw [KadomtsevPetviashvili.partialXi_apply,
        show (fun s ↦ KadomtsevPetviashvili.partialXi
          (KadomtsevPetviashvili.partialXi φ₁) s b 0) = fun _ ↦ (0 : ℝ) from
          funext fun s ↦ h_xi2 s b]
      exact (hasDerivAt_const a (0 : ℝ)).deriv
    have h_chi1 : ∀ a b t, KadomtsevPetviashvili.partialChi φ₁ a b t = 2 * b := by
      intro a b t
      rw [KadomtsevPetviashvili.partialChi_apply]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 2 * kpCoeffC P * a * t) (2 * b) b := by
        simpa using ((hasDerivAt_pow 2 b).sub_const (2 * kpCoeffC P * a * t))
      exact hd.deriv
    have h_chi2 : KadomtsevPetviashvili.partialChi
        (KadomtsevPetviashvili.partialChi φ₁) ξ χ 0 = 2 := by
      rw [KadomtsevPetviashvili.partialChi_apply,
        show (fun y ↦ KadomtsevPetviashvili.partialChi φ₁ ξ y 0) = fun y ↦ 2 * y from
          funext fun y ↦ h_chi1 ξ y 0]
      have hd : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 χ := by
        simpa using (hasDerivAt_id χ).const_mul (2 : ℝ)
      exact hd.deriv
    have h_long : KadomtsevPetviashvili.partialXi
        (fun s y t ↦ KadomtsevPetviashvili.partialTau φ₁ s y t +
          kpCoeffA P * φ₁ s y t * KadomtsevPetviashvili.partialXi φ₁ s y t +
          kpCoeffB P * KadomtsevPetviashvili.partialXi
            (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ₁)) s y t)
        ξ χ 0 = -2 * kpCoeffC P := by
      rw [KadomtsevPetviashvili.partialXi_apply,
        show (fun s ↦ KadomtsevPetviashvili.partialTau φ₁ s χ 0 +
          kpCoeffA P * φ₁ s χ 0 * KadomtsevPetviashvili.partialXi φ₁ s χ 0 +
          kpCoeffB P * KadomtsevPetviashvili.partialXi
            (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ₁)) s χ 0) =
          fun s ↦ -2 * kpCoeffC P * s from funext fun s ↦ by
            rw [h_tau, h_xi0, h_xi3]; ring]
      have hd : HasDerivAt (fun s : ℝ ↦ -2 * kpCoeffC P * s) (-2 * kpCoeffC P) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (-2 * kpCoeffC P)
      exact hd.deriv
    have hCne : kpCoeffC P ≠ 0 := (kpCoeffC_pos P).ne'
    simp only [unscaledKpResidual_apply, h_long, h_chi2]
    refine ⟨by ring, ?_⟩
    intro h0
    apply hCne
    linarith

end Papers.arxiv_2310_03329
