module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.PlanarHarmonics
public import Papers.arxiv_2309_07889.RadialOxygen

/-!
# Oxygen Perturbation Response of Inner Tumor Interfaces (Appendix A, Lemma A.3)

Formalization of Appendix A Lemma A.3 ("Perturbation response") from Erik Blom and Stefan Engblom,
*Morphological stability for in silico models of avascular tumors* (`arXiv:2309.07889`,
`main.tex` lines 2150–2300).

## Main declarations

- **Interface perturbation ratios (`eq:regional_perturbation_coefficients`)**:
  `Papers.«arxiv-2309.07889».alphaQRatio`, `Papers.«arxiv-2309.07889».alphaNRatio`,
  `Papers.«arxiv-2309.07889».alphaQRatio_pos`, `Papers.«arxiv-2309.07889».alphaNRatio_pos`,
  `Papers.«arxiv-2309.07889».alphaQRatio_rn_zero`, `Papers.«arxiv-2309.07889».alphaQRatio_one`,
  `Papers.«arxiv-2309.07889».alphaNRatio_one`.
- **Radial oxygen branch derivatives & second-derivative jumps (`eq:PDE_oxygen_radialsymmetry`)**:
  `Papers.«arxiv-2309.07889».radialOxygenOuterBranch`,
  `Papers.«arxiv-2309.07889».radialOxygenAnnulusBranch`,
  `Papers.«arxiv-2309.07889».radialOxygenOuterDeriv`,
  `Papers.«arxiv-2309.07889».radialOxygenAnnulusDeriv`,
  `Papers.«arxiv-2309.07889».hasDerivAt_radialOxygenOuterDeriv`,
  `Papers.«arxiv-2309.07889».hasDerivAt_radialOxygenAnnulusDeriv`,
  `Papers.«arxiv-2309.07889».radialOxygen_secondDeriv_jump_rp`,
  `Papers.«arxiv-2309.07889».radialOxygen_secondDeriv_jump_rn`,
  `Papers.«arxiv-2309.07889».radialOxygen_perturbation_jump_rp`,
  `Papers.«arxiv-2309.07889».radialOxygen_perturbation_jump_rn`.
- **Harmonic perturbation response (`lemma:oxygen_perturbation_resonse`,
  `eq:oxygen_perturbations_continuity`–`eq:oxygen_perturbations_threshold_relations`)**:
  `Papers.«arxiv-2309.07889».oxygen_perturbation_response`,
  `Papers.«arxiv-2309.07889».oxygen_perturbation_response_rn_zero`,
  `Papers.«arxiv-2309.07889».oxygen_perturbation_response_planar`.
- **Constructive existence and positivity witnesses**:
  `Papers.«arxiv-2309.07889».oxygen_perturbation_coefficients_exists`,
  `Papers.«arxiv-2309.07889».oxygen_perturbation_coefficients_rn_zero_exists`,
  `Papers.«arxiv-2309.07889».alphaQRatio_standard_pos`,
  `Papers.«arxiv-2309.07889».alphaNRatio_standard_pos`.

## Source correspondence

- `main.tex` (`\label{apx:propositions_stability_analysis}`):
  - `\label{eq:regional_perturbation_coefficients}`: `alphaQRatio`, `alphaNRatio`,
    `oxygen_perturbation_response`.
  - `\label{eq:oxygen_perturbations}`: `planarHarmonicMode`, `radialOxygenOuterBranch`,
    `radialOxygenAnnulusBranch`.
  - `\label{eq:oxygen_perturbations_continuity}`,
    `\label{eq:oxygen_perturbations_derivative_continuity}`,
    `\label{eq:oxygen_threshold_relations}`,
    `\label{eq:oxygen_perturbations_threshold_relations}`: `radialOxygen_perturbation_jump_rp`,
    `radialOxygen_perturbation_jump_rn`, `oxygen_perturbation_response`,
    `oxygen_perturbation_response_planar`.
  - `\label{lemma:oxygen_perturbation_resonse}`: `oxygen_perturbation_response`,
    `oxygen_perturbation_response_rn_zero`, `oxygen_perturbation_response_planar`,
    `oxygen_perturbation_coefficients_exists`.

## Formalization notes

For `r_n = 0` (no necrotic core), regularity at the origin holds directly in the inner
living disk (`a_2^(q) = 0`), yielding `eq:regional_perturbation_coefficients` for `α_k^(q)` with
`α_k^(n) = 0` (`oxygen_perturbation_response_rn_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Regional Perturbation Ratios (`eq:regional_perturbation_coefficients`) -/

section Ratios

/-- Dimensionless quiescent/proliferative interface perturbation ratio `α_k^(q) / α_k^(p)`
(`eq:regional_perturbation_coefficients`). -/
def alphaQRatio (k : ℕ) (rn rq rp : ℝ) : ℝ :=
  (1 / ((k : ℝ) * rq ^ (k - 1) * rp ^ (k - 1))) *
    ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ 2 - rn ^ 2)) *
    ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k)))

theorem alphaQRatio_def (k : ℕ) (rn rq rp : ℝ) :
    alphaQRatio k rn rq rp =
      (1 / ((k : ℝ) * rq ^ (k - 1) * rp ^ (k - 1))) *
        ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ 2 - rn ^ 2)) *
        ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k))) :=
  rfl

/-- Dimensionless necrotic interface perturbation ratio `α_k^(n) / α_k^(p)`
(`eq:regional_perturbation_coefficients`). -/
def alphaNRatio (k : ℕ) (rn rp : ℝ) : ℝ :=
  (rn ^ (k - 1) / rp ^ (k - 1)) * ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k)))

theorem alphaNRatio_def (k : ℕ) (rn rp : ℝ) :
    alphaNRatio k rn rp =
      (rn ^ (k - 1) / rp ^ (k - 1)) * ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k))) :=
  rfl

@[simp]
theorem alphaQRatio_rn_zero {k : ℕ} (hk : 1 ≤ k) {rq rp : ℝ} (hrq : rq ≠ 0) :
    alphaQRatio k 0 rq rp =
      (rq ^ (k - 1) / ((k : ℝ) * rp ^ (k - 1))) * (1 - rp ^ (2 * k)) := by
  have h2k : 2 * k ≠ 0 := by omega
  have hpow : rq ^ (2 * k) = rq ^ (k - 1) * rq ^ 2 * rq ^ (k - 1) := by
    rw [← pow_add, ← pow_add, show k - 1 + 2 + (k - 1) = 2 * k by omega]
  rw [alphaQRatio_def, zero_pow h2k, zero_pow (by norm_num), sub_zero, sub_zero, sub_zero, div_one,
    hpow]
  field_simp [hrq]

theorem alphaQRatio_one {rn rq rp : ℝ} (hsq : rn ^ 2 ≠ rq ^ 2) :
    alphaQRatio 1 rn rq rp = (1 - rp ^ 2) / (1 - rn ^ 2) := by
  have hdiff : rq ^ 2 - rn ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  rw [alphaQRatio_def]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, div_one]
  field_simp [hdiff]

@[simp]
theorem alphaNRatio_rn_zero {k : ℕ} (hk : 2 ≤ k) (rp : ℝ) :
    alphaNRatio k 0 rp = 0 := by
  have hkm : k - 1 ≠ 0 := by omega
  rw [alphaNRatio_def, zero_pow hkm, zero_div, zero_mul]

@[simp]
theorem alphaNRatio_one (rn rp : ℝ) :
    alphaNRatio 1 rn rp = (1 - rp ^ 2) / (1 - rn ^ 2) := by
  simp [alphaNRatio_def]

/-- Strict positivity of `alphaQRatio k rn rq rp` when `k ≥ 1` and `0 ≤ r_n < r_q < r_p < 1`. -/
theorem alphaQRatio_pos {k : ℕ} (hk : 1 ≤ k) {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn < rq)
    (hrqp : rq < rp) (hrp : rp < 1) : 0 < alphaQRatio k rn rq rp := by
  have hrq_pos : 0 < rq := hrn.trans_lt hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k : 2 * k ≠ 0 := by omega
  have hden_pos : 0 < (k : ℝ) * rq ^ (k - 1) * rp ^ (k - 1) :=
    mul_pos (mul_pos hk_pos (pow_pos hrq_pos _)) (pow_pos hrp_pos _)
  have hsq : 0 < rq ^ 2 - rn ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hrnq)
  have hpow : 0 < rq ^ (2 * k) - rn ^ (2 * k) :=
    sub_pos.mpr (pow_lt_pow_left₀ hrnq hrn h2k)
  have hrp2k : 0 < 1 - rp ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hrp_pos.le hrp h2k)
  have hrn2k : 0 < 1 - rn ^ (2 * k) :=
    sub_pos.mpr (pow_lt_one₀ hrn (hrnq.trans (hrqp.trans hrp)) h2k)
  rw [alphaQRatio_def]
  exact mul_pos (mul_pos (div_pos one_pos hden_pos) (div_pos hpow hsq)) (div_pos hrp2k hrn2k)

/-- Strict positivity of `alphaNRatio k rn rp` when `k ≥ 1` and `0 < r_n < r_p < 1`. -/
theorem alphaNRatio_pos {k : ℕ} (hk : 1 ≤ k) {rn rp : ℝ} (hrn : 0 < rn) (hrnp : rn < rp)
    (hrp : rp < 1) : 0 < alphaNRatio k rn rp := by
  have hrp_pos : 0 < rp := hrn.trans hrnp
  have h2k : 2 * k ≠ 0 := by omega
  have hrp2k : 0 < 1 - rp ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hrp_pos.le hrp h2k)
  have hrn2k : 0 < 1 - rn ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hrn.le (hrnp.trans hrp) h2k)
  rw [alphaNRatio_def]
  exact mul_pos (div_pos (pow_pos hrn _) (pow_pos hrp_pos _)) (div_pos hrp2k hrn2k)

/-- Nonnegativity of `alphaNRatio k rn rp` when `0 ≤ r_n ≤ r_p ≤ 1` (`r_n < 1`). -/
theorem alphaNRatio_nonneg {k : ℕ} {rn rp : ℝ} (hrn : 0 ≤ rn) (hrnp : rn ≤ rp) (hrp : rp ≤ 1) :
    0 ≤ alphaNRatio k rn rp := by
  rcases eq_or_lt_of_le (hrn.trans hrnp) with h0 | hrp_pos
  · have hrn0 : rn = 0 := le_antisymm (hrnp.trans h0.symm.le) hrn
    rw [alphaNRatio_def, hrn0, ← h0]
    exact mul_nonneg (div_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _))
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ le_rfl zero_le_one))
        (sub_nonneg.mpr (pow_le_one₀ le_rfl zero_le_one)))
  · rw [alphaNRatio_def]
    by_cases h2k : 2 * k = 0
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · by_cases heq : rn = 1
      · subst heq
        have hrp1 : rp = 1 := le_antisymm hrp hrnp
        subst hrp1; simp
      · have h1p : 0 ≤ 1 - rp ^ (2 * k) := sub_nonneg.mpr (pow_le_one₀ hrp_pos.le hrp)
        have h1n : 0 < 1 - rn ^ (2 * k) :=
          sub_pos.mpr (pow_lt_one₀ hrn (lt_of_le_of_ne (hrnp.trans hrp) heq) h2k)
        exact mul_nonneg (div_nonneg (pow_nonneg hrn _) (pow_nonneg hrp_pos.le _))
          (div_nonneg h1p h1n.le)

end Ratios

/-! ### 2. Branch Oxygen Profiles, First and Second Derivatives, and Jumps -/

section OxygenSecondDerivatives

/-- Smooth radial oxygen outer branch `c^(ext)(r) = 1 + (λ/2)(r_p² - r_n²) log r`. -/
def radialOxygenOuterBranch (lam rn rp r : ℝ) : ℝ :=
  1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log r

theorem radialOxygenOuterBranch_def (lam rn rp r : ℝ) :
    radialOxygenOuterBranch lam rn rp r = 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log r :=
  rfl

theorem radialOxygenOuterBranch_eq_radialOxygen (lam kappaDeath rn : ℝ) {rp r : ℝ}
    (hr : rp ≤ r) :
    radialOxygenOuterBranch lam rn rp r = radialOxygen lam kappaDeath rn rp r := by
  rw [radialOxygenOuterBranch_def, radialOxygen_of_le _ _ _ hr]

/-- Smooth radial oxygen annular branch
`c^(ann)(r) = 1 + (λ/2)(r_p² log r_p - r_n² log r + (r² - r_p²)/2)`. -/
def radialOxygenAnnulusBranch (lam rn rp r : ℝ) : ℝ :=
  1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2)

theorem radialOxygenAnnulusBranch_def (lam rn rp r : ℝ) :
    radialOxygenAnnulusBranch lam rn rp r =
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2) :=
  rfl

theorem radialOxygenAnnulusBranch_eq_radialOxygen (lam kappaDeath : ℝ) {rn r rp : ℝ}
    (hr₁ : rn ≤ r) (hr₂ : r ≤ rp) :
    radialOxygenAnnulusBranch lam rn rp r = radialOxygen lam kappaDeath rn rp r := by
  rw [radialOxygenAnnulusBranch_def, radialOxygen_of_mem_Icc _ _ hr₁ hr₂]

/-- Radial derivative of `radialOxygenOuterBranch lam rn rp`: `(λ / (2 r)) (r_p² - r_n²)`. -/
def radialOxygenOuterDeriv (lam rn rp r : ℝ) : ℝ :=
  (lam / (2 * r)) * (rp ^ 2 - rn ^ 2)

theorem radialOxygenOuterDeriv_def (lam rn rp r : ℝ) :
    radialOxygenOuterDeriv lam rn rp r = (lam / (2 * r)) * (rp ^ 2 - rn ^ 2) := rfl

/-- Radial derivative of `radialOxygenAnnulusBranch lam rn rp`: `(λ / (2 r)) (r² - r_n²)`. -/
def radialOxygenAnnulusDeriv (lam rn r : ℝ) : ℝ :=
  (lam / (2 * r)) * (r ^ 2 - rn ^ 2)

theorem radialOxygenAnnulusDeriv_def (lam rn r : ℝ) :
    radialOxygenAnnulusDeriv lam rn r = (lam / (2 * r)) * (r ^ 2 - rn ^ 2) := rfl

@[simp]
theorem radialOxygenAnnulusDeriv_self (lam rn : ℝ) :
    radialOxygenAnnulusDeriv lam rn rn = 0 := by
  simp [radialOxygenAnnulusDeriv_def]

@[simp]
theorem radialOxygenAnnulusDeriv_rn_zero (lam r : ℝ) (hr : r ≠ 0) :
    radialOxygenAnnulusDeriv lam 0 r = (lam / 2) * r := by
  rw [radialOxygenAnnulusDeriv_def]; field_simp [hr]; ring

theorem hasDerivAt_radialOxygenOuterBranch (lam rn rp : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialOxygenOuterBranch lam rn rp) (radialOxygenOuterDeriv lam rn rp r) r := by
  rw [radialOxygenOuterDeriv_def]
  have hfn : radialOxygenOuterBranch lam rn rp =
      fun t ↦ 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log t := rfl
  rw [hfn]
  refine (((Real.hasDerivAt_log hr).const_mul ((lam / 2) * (rp ^ 2 - rn ^ 2))).const_add
    1).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialOxygenAnnulusBranch (lam rn rp : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialOxygenAnnulusBranch lam rn rp) (radialOxygenAnnulusDeriv lam rn r) r := by
  rw [radialOxygenAnnulusDeriv_def]
  have h1 : HasDerivAt (fun t ↦ rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t)
      (-(rn ^ 2 * r⁻¹)) r := by
    simpa using (hasDerivAt_const r (rp ^ 2 * Real.log rp)).fun_sub
      ((Real.hasDerivAt_log hr).const_mul (rn ^ 2))
  have h2 : HasDerivAt (fun t ↦ (t ^ 2 - rp ^ 2) / 2) r r := by
    simpa using ((hasDerivAt_pow 2 r).sub_const (rp ^ 2)).div_const 2
  have hfn : radialOxygenAnnulusBranch lam rn rp =
      fun t ↦ 1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t +
        (t ^ 2 - rp ^ 2) / 2) := rfl
  rw [hfn]
  refine (((h1.add h2).const_mul (lam / 2)).const_add 1).congr_deriv ?_
  field_simp [hr]; ring

/-- Second derivative of `radialOxygenOuterBranch`: `-(λ / (2 r²)) (r_p² - r_n²)`. -/
theorem hasDerivAt_radialOxygenOuterDeriv (lam rn rp : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialOxygenOuterDeriv lam rn rp)
      (-(lam / (2 * r ^ 2)) * (rp ^ 2 - rn ^ 2)) r := by
  have hfn : radialOxygenOuterDeriv lam rn rp =
      fun t ↦ ((lam / 2) * (rp ^ 2 - rn ^ 2)) * t⁻¹ := by
    ext t; rw [radialOxygenOuterDeriv_def]; ring
  rw [hfn]
  refine ((hasDerivAt_inv hr).const_mul ((lam / 2) * (rp ^ 2 - rn ^ 2))).congr_deriv ?_
  field_simp [hr]

/-- Second derivative of `radialOxygenAnnulusBranch`: `(λ / (2 r²)) (r² + r_n²)`. -/
theorem hasDerivAt_radialOxygenAnnulusDeriv (lam rn : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialOxygenAnnulusDeriv lam rn) ((lam / (2 * r ^ 2)) * (r ^ 2 + rn ^ 2)) r := by
  have hfn : radialOxygenAnnulusDeriv lam rn = fun t ↦ (lam / 2) * (t - rn ^ 2 * t⁻¹) := by
    ext t
    rw [radialOxygenAnnulusDeriv_def]
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [ht]
  rw [hfn]
  refine (((hasDerivAt_id r).sub ((hasDerivAt_inv hr).const_mul (rn ^ 2))).const_mul
    (lam / 2)).congr_deriv ?_
  field_simp [hr]; ring

/-- Second-derivative jump at `r_p`: `c_ann''(r_p) - c_ext''(r_p) = λ`. -/
theorem radialOxygen_secondDeriv_jump_rp (lam rn : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    (lam / (2 * rp ^ 2)) * (rp ^ 2 + rn ^ 2) - (-(lam / (2 * rp ^ 2)) * (rp ^ 2 - rn ^ 2)) =
      lam := by
  field_simp [hrp]; ring

/-- Second-derivative jump at `r_n`: `c_n''(r_n) - c_ann''(r_n) = -λ`. -/
theorem radialOxygen_secondDeriv_jump_rn (lam : ℝ) {rn : ℝ} (hrn : rn ≠ 0) :
    0 - (lam / (2 * rn ^ 2)) * (rn ^ 2 + rn ^ 2) = -lam := by
  field_simp [hrn]; ring

/-- Deriving `β_ext'(r_p) - β_p'(r_p) = λ α_p` from first-order normal-derivative continuity at
`r = r_p`. -/
theorem radialOxygen_perturbation_jump_rp {lam rn rp alphaP θ : ℝ} {k : ℕ}
    (hrp : 0 < rp) {βExt' βP' tang₁ tang₂ : ℝ → ℝ}
    (hβExt' : ContinuousAt βExt' rp) (hβP' : ContinuousAt βP' rp)
    (htang₁ : ContinuousAt tang₁ 0) (htang₂ : ContinuousAt tang₂ 0)
    (hderiv :
      deriv (fun ε ↦ ⟪radialOxygenOuterDeriv lam rn rp (perturbedRadius rp alphaP k ε θ) •
        polarUnitVec θ + ε • ((βExt' (perturbedRadius rp alphaP k ε θ) * Real.cos (k * θ)) •
        polarUnitVec θ + tang₁ ε • polarTanVec θ), perturbedNormalVec rp alphaP k ε θ⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪radialOxygenAnnulusDeriv lam rn (perturbedRadius rp alphaP k ε θ) •
        polarUnitVec θ + ε • ((βP' (perturbedRadius rp alphaP k ε θ) * Real.cos (k * θ)) •
        polarUnitVec θ + tang₂ ε • polarTanVec θ), perturbedNormalVec rp alphaP k ε θ⟫_ℝ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) :
    βExt' rp - βP' rp = lam * alphaP := by
  have hcont := perturbation_derivative_continuity hrp
    (hasDerivAt_radialOxygenOuterDeriv lam rn rp hrp.ne')
    (hasDerivAt_radialOxygenAnnulusDeriv lam rn hrp.ne')
    hβExt' hβP' htang₁ htang₂ hderiv hcos
  have hjump := radialOxygen_secondDeriv_jump_rp lam rn hrp.ne'
  linear_combination hcont + alphaP * hjump

/-- Deriving `β_q'(r_n) - β_n'(r_n) = -λ α_n` from first-order normal-derivative continuity at
`r = r_n > 0`. -/
theorem radialOxygen_perturbation_jump_rn {lam rn alphaN θ : ℝ} {k : ℕ}
    (hrn : 0 < rn) {βQ' βN' tang₁ tang₂ : ℝ → ℝ}
    (hβQ' : ContinuousAt βQ' rn) (hβN' : ContinuousAt βN' rn)
    (htang₁ : ContinuousAt tang₁ 0) (htang₂ : ContinuousAt tang₂ 0)
    (hderiv :
      deriv (fun ε ↦ ⟪radialOxygenAnnulusDeriv lam rn (perturbedRadius rn alphaN k ε θ) •
        polarUnitVec θ + ε • ((βQ' (perturbedRadius rn alphaN k ε θ) * Real.cos (k * θ)) •
        polarUnitVec θ + tang₁ ε • polarTanVec θ), perturbedNormalVec rn alphaN k ε θ⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪(0 : ℝ) • polarUnitVec θ +
        ε • ((βN' (perturbedRadius rn alphaN k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang₂ ε • polarTanVec θ), perturbedNormalVec rn alphaN k ε θ⟫_ℝ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) :
    βQ' rn - βN' rn = -lam * alphaN := by
  have hcont := perturbation_derivative_continuity hrn
    (hasDerivAt_radialOxygenAnnulusDeriv lam rn hrn.ne')
    (hasDerivAt_const rn (0 : ℝ))
    hβQ' hβN' htang₁ htang₂ hderiv hcos
  have hjump := radialOxygen_secondDeriv_jump_rn lam hrn.ne'
  linear_combination hcont + alphaN * hjump

end OxygenSecondDerivatives

/-! ### 3. Appendix A Lemma A.3 (`lemma:oxygen_perturbation_resonse`) -/

section LemmaA3

private lemma ratio_mul_sub_recips {k : ℕ} (hk : 1 ≤ k) {rn rq : ℝ}
    (hrn : 0 < rn) (hrq : 0 < rq) :
    rn * ((rq / rn) ^ k - (rn / rq) ^ k) =
      (rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ k * rn ^ (k - 1)) := by
  have hrnk : rn ^ k = rn * rn ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hrq2k : rq ^ (2 * k) = (rq ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
  have hrn2k : rn ^ (2 * k) = (rn ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
  rw [div_pow, div_pow, hrq2k, hrn2k, hrnk]
  field_simp [hrn.ne', hrq.ne']

/-- **Oxygen perturbation response**: for `0 < r_n < r_q < r_p < 1` and mode `k ≥ 1`, solving the
linearized harmonic oxygen continuity, derivative-jump, and threshold conditions yields the exact
interface perturbation ratios `α_k^(q) = alphaQRatio k r_n r_q r_p * α_k^(p)` and
`α_k^(n) = alphaNRatio k r_n r_p * α_k^(p)`. -/
theorem oxygen_perturbation_response {k : ℕ} (hk : 1 ≤ k) {lam rn rq rp : ℝ}
    (hlam : lam ≠ 0) (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ}
    (houter : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hcont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hcont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq)
    (hcont_rn : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn)
    (hderiv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hderiv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q a2Q) rq = 0)
    (hderiv_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN)
    (hthresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0)
    (hthresh_rn : alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0) :
    alphaQ = alphaQRatio k rn rq rp * alphaP ∧ alphaN = alphaNRatio k rn rp * alphaP := by
  have hk0 : k ≠ 0 := by omega
  have hrq_pos : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have hrp_lt1 : rp ^ (2 * k) < 1 := pow_lt_one₀ hrp_pos.le hrp (by omega)
  have hrn_lt1 : rn ^ (2 * k) < 1 := pow_lt_one₀ hrn.le (hrnq.trans (hrqp.trans hrp)) (by omega)
  have hdiff_sq : rq ^ 2 - rn ^ 2 ≠ 0 :=
    (sub_pos.mpr (sq_lt_sq' (by linarith) hrnq)).ne'
  obtain ⟨ha1PQ, ha2PQ⟩ := planarRadialAmp_eq_of_eq_of_deriv_eq hk0 hrq_pos.ne' hcont_rq
    (sub_eq_zero.mp hderiv_rq)
  subst ha1PQ ha2PQ
  have hβq_rn : planarRadialAmp k a1P a2P rn = 0 := by
    simpa [radialOxygenAnnulusDeriv_self] using hthresh_rn
  have ha1N : a1N = 0 := by
    rw [hβq_rn, planarRadialAmp_zero_second] at hcont_rn
    exact (mul_eq_zero.mp hcont_rn.symm).resolve_right (pow_ne_zero k hrn.ne')
  subst ha1N
  have hdβn : deriv (planarRadialAmp k 0 0) rn = 0 := by
    rw [deriv_planarRadialAmp k 0 0 hrn.ne']; ring
  have hdβq_rn : deriv (planarRadialAmp k a1P a2P) rn = -lam * alphaN := by
    rw [hdβn, sub_zero] at hderiv_rn; exact hderiv_rn
  have hval_rp : 2 * (k : ℝ) * planarRadialAmp k a1P a2P rp =
      (-lam * rn * alphaN) * (rp / rn) ^ k + (lam * rn * alphaN) * (rn / rp) ^ k := by
    have h := two_mul_natCast_mul_planarRadialAmp_eq k a1P a2P hrn.ne' hrp_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h; linear_combination h
  have hder_rp : 2 * (rp * deriv (planarRadialAmp k a1P a2P) rp) =
      (-lam * rn * alphaN) * (rp / rn) ^ k - (lam * rn * alphaN) * (rn / rp) ^ k := by
    have h := two_mul_mul_deriv_planarRadialAmp_eq k a1P a2P hrn.ne' hrp_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h; linear_combination h
  have hExt_rel := (planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.2.2
  have hExt_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp =
      deriv (planarRadialAmp k a1P a2P) rp + lam * alphaP := by linarith
  rw [hcont_rp, hExt_rp] at hExt_rel
  have hmain : (rp ^ (2 * k) + 1) * (2 * (k : ℝ) * planarRadialAmp k a1P a2P rp) -
      (rp ^ (2 * k) - 1) * (2 * (rp * deriv (planarRadialAmp k a1P a2P) rp)) =
      (rp ^ (2 * k) - 1) * (2 * lam * rp * alphaP) := by
    linear_combination -2 * hExt_rel
  have hpow_rn2k : (rn / rp) ^ k * rp ^ (2 * k) = (rp / rn) ^ k * rn ^ (2 * k) := by
    have h1 : rp ^ (2 * k) = (rp ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    have h2 : rn ^ (2 * k) = (rn ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    rw [div_pow, div_pow, h1, h2]; field_simp [hrn.ne', hrp_pos.ne']
  have hlhs_eq : (rp ^ (2 * k) + 1) * (2 * (k : ℝ) * planarRadialAmp k a1P a2P rp) -
      (rp ^ (2 * k) - 1) * (2 * (rp * deriv (planarRadialAmp k a1P a2P) rp)) =
      -2 * lam * rn * alphaN * (rp / rn) ^ k * (1 - rn ^ (2 * k)) := by
    rw [hval_rp, hder_rp]
    linear_combination 2 * lam * rn * alphaN * hpow_rn2k
  rw [hlhs_eq] at hmain
  have hpow_rp : rn * (rp / rn) ^ k = (rp ^ k / rn ^ (k - 1)) := by
    have hrnk : rn ^ k = rn * rn ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [div_pow, hrnk]; field_simp [hrn.ne']
  have hrp_pow : rp ^ k = rp * rp ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have halphaN_eq : alphaN = alphaNRatio k rn rp * alphaP := by
    have hmul : alphaN * (rn * (rp / rn) ^ k * (1 - rn ^ (2 * k))) =
        alphaP * rp * (1 - rp ^ (2 * k)) := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hlam)
      linear_combination hmain
    rw [hpow_rp, hrp_pow] at hmul
    have hden_ne : (rp * rp ^ (k - 1) / rn ^ (k - 1)) * (1 - rn ^ (2 * k)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hrp_pos.ne' (pow_ne_zero _ hrp_pos.ne'))
        (pow_ne_zero _ hrn.ne')) (sub_pos.mpr hrn_lt1).ne'
    rw [alphaNRatio_def]
    calc alphaN
        = (alphaP * rp * (1 - rp ^ (2 * k))) /
            ((rp * rp ^ (k - 1) / rn ^ (k - 1)) * (1 - rn ^ (2 * k))) :=
          eq_div_of_mul_eq hden_ne hmul
      _ = ((rn ^ (k - 1) / rp ^ (k - 1)) * ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k)))) * alphaP := by
          field_simp [hrn.ne', hrp_pos.ne', (sub_pos.mpr hrn_lt1).ne']
  have hval_rq : 2 * (k : ℝ) * planarRadialAmp k a1P a2P rq =
      (-lam * rn * alphaN) * (rq / rn) ^ k + (lam * rn * alphaN) * (rn / rq) ^ k := by
    have h := two_mul_natCast_mul_planarRadialAmp_eq k a1P a2P hrn.ne' hrq_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h; linear_combination h
  have hthresh_mul :
      alphaQ * ((k : ℝ) * lam * (rq ^ 2 - rn ^ 2) / rq) =
        lam * alphaN * (rn * ((rq / rn) ^ k - (rn / rq) ^ k)) := by
    have hth := congrArg (fun z ↦ 2 * (k : ℝ) * z) hthresh_rq
    simp only [mul_zero, radialOxygenAnnulusDeriv_def] at hth
    rw [mul_add, hval_rq] at hth
    have hclean : 2 * (k : ℝ) * (alphaQ * (lam / (2 * rq) * (rq ^ 2 - rn ^ 2))) =
        alphaQ * ((k : ℝ) * lam * (rq ^ 2 - rn ^ 2) / rq) := by
      field_simp [hrq_pos.ne']
    linarith
  rw [ratio_mul_sub_recips hk hrn hrq_pos, halphaN_eq] at hthresh_mul
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hcoeff_ne : (k : ℝ) * lam * (rq ^ 2 - rn ^ 2) / rq ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hk_ne hlam) hdiff_sq) hrq_pos.ne'
  have halphaQ_eq : alphaQ = alphaQRatio k rn rq rp * alphaP := by
    rw [alphaQRatio_def]
    calc alphaQ
        = (lam * (alphaNRatio k rn rp * alphaP) *
            ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ k * rn ^ (k - 1)))) /
            ((k : ℝ) * lam * (rq ^ 2 - rn ^ 2) / rq) := eq_div_of_mul_eq hcoeff_ne hthresh_mul
      _ = ((1 / ((k : ℝ) * rq ^ (k - 1) * rp ^ (k - 1))) *
            ((rq ^ (2 * k) - rn ^ (2 * k)) / (rq ^ 2 - rn ^ 2)) *
            ((1 - rp ^ (2 * k)) / (1 - rn ^ (2 * k)))) * alphaP := by
          rw [alphaNRatio_def, show rq ^ k = rq * rq ^ (k - 1) by
            rw [← pow_succ', show k - 1 + 1 = k by omega]]
          field_simp [hlam, hk_ne, hrn.ne', hrq_pos.ne', hrp_pos.ne', hdiff_sq,
            (sub_pos.mpr hrn_lt1).ne']
  exact ⟨halphaQ_eq, halphaN_eq⟩

/-- **Boundary case `r_n = 0` of oxygen perturbation response**: when no necrotic core exists,
regularity at the origin (`a_2^(q) = 0`) yields `α_k^(q) = alphaQRatio k 0 r_q r_p * α_k^(p)`. -/
theorem oxygen_perturbation_response_rn_zero {k : ℕ} (hk : 1 ≤ k) {lam rq rp : ℝ}
    (hlam : lam ≠ 0) (hrq : 0 < rq) (hrqp : rq < rp)
    {a1Ext a2Ext a1P a2P a1Q alphaP alphaQ : ℝ}
    (houter : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hcont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hcont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q 0 rq)
    (hderiv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hderiv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q 0) rq = 0)
    (hthresh_rq : alphaQ * radialOxygenAnnulusDeriv lam 0 rq + planarRadialAmp k a1Q 0 rq = 0) :
    alphaQ = alphaQRatio k 0 rq rp * alphaP := by
  have hk0 : k ≠ 0 := by omega
  have hrp_pos : 0 < rp := hrq.trans hrqp
  obtain ⟨ha1PQ, ha2PQ⟩ := planarRadialAmp_eq_of_eq_of_deriv_eq hk0 hrq.ne' hcont_rq
    (sub_eq_zero.mp hderiv_rq)
  subst ha1PQ ha2PQ
  have hreg : rp * deriv (planarRadialAmp k a1P 0) rp =
      (k : ℝ) * planarRadialAmp k a1P 0 rp :=
    mul_deriv_planarRadialAmp_zero_second k a1P hrp_pos.ne'
  have hExt_rel := (planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.2.2
  have hExt_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp =
      deriv (planarRadialAmp k a1P 0) rp + lam * alphaP := by linarith
  rw [hcont_rp, hExt_rp, mul_add, hreg] at hExt_rel
  have hβp_rp : 2 * (k : ℝ) * planarRadialAmp k a1P 0 rp =
      -(1 - rp ^ (2 * k)) * lam * rp * alphaP := by linarith
  have hscale := planarRadialAmp_two_point_zero_second k a1P rp rq
  have hrp_pow : rp ^ k = rp * rp ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hrq_pow : rq ^ k = rq * rq ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hβq_rq : (k : ℝ) * rp ^ k * planarRadialAmp k a1P 0 rq =
      -(1 / 2) * rq ^ k * (1 - rp ^ (2 * k)) * lam * rp * alphaP := by
    calc (k : ℝ) * rp ^ k * planarRadialAmp k a1P 0 rq
        = (k : ℝ) * (rp ^ k * planarRadialAmp k a1P 0 rq) := by ring
      _ = (k : ℝ) * (rq ^ k * planarRadialAmp k a1P 0 rp) := by rw [hscale]
      _ = (1 / 2) * rq ^ k * (2 * (k : ℝ) * planarRadialAmp k a1P 0 rp) := by ring
      _ = -(1 / 2) * rq ^ k * (1 - rp ^ (2 * k)) * lam * rp * alphaP := by rw [hβp_rp]; ring
  rw [radialOxygenAnnulusDeriv_rn_zero lam rq hrq.ne'] at hthresh_rq
  have hβq_val : planarRadialAmp k a1P 0 rq = -(lam / 2) * rq * alphaQ := by linarith
  rw [hβq_val] at hβq_rq
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hcoeff_ne : -(lam / 2) * rq * (k : ℝ) * rp ^ k ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hrq.ne') hk_ne) (pow_ne_zero k hrp_pos.ne')
    exact neg_ne_zero.mpr (div_ne_zero hlam two_ne_zero)
  have hmul : alphaQ * (-(lam / 2) * rq * (k : ℝ) * rp ^ k) =
      -(1 / 2) * rq ^ k * (1 - rp ^ (2 * k)) * lam * rp * alphaP := by linarith
  rw [alphaQRatio_rn_zero hk hrq.ne']
  calc alphaQ
      = (-(1 / 2) * rq ^ k * (1 - rp ^ (2 * k)) * lam * rp * alphaP) /
          (-(lam / 2) * rq * (k : ℝ) * rp ^ k) := eq_div_of_mul_eq hcoeff_ne hmul
    _ = ((rq ^ (k - 1) / ((k : ℝ) * rp ^ (k - 1))) * (1 - rp ^ (2 * k))) * alphaP := by
        rw [hrp_pow, hrq_pow]; field_simp [hlam, hrq.ne', hrp_pos.ne', hk_ne]

private lemma planarRadialPert_conds {q q' : ℝ → ℝ} {k : ℕ} {a₁ a₂ r ζ : ℝ} (hr : 0 < r)
    (hq : ∀ᶠ s in 𝓝 r, HasDerivAt q (q' s) s) :
    (∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun x ↦ q ‖x‖ + ε * planarHarmonicMode k a₁ a₂ x)
      (perturbedCurve r ζ k ε 0)) ∧
    (∀ᶠ ε in 𝓝 0, (fun s ↦ q ‖s • polarUnitVec 0‖ +
      ε * planarHarmonicMode k a₁ a₂ (s • polarUnitVec 0)) =ᶠ[𝓝 (perturbedRadius r ζ k ε 0)]
      fun s ↦ q s + ε * planarRadialAmp k a₁ a₂ s * Real.cos (k * 0)) ∧
    (∀ᶠ ε in 𝓝 0, (fun ψ ↦ q ‖perturbedRadius r ζ k ε 0 • polarUnitVec ψ‖ +
      ε * planarHarmonicMode k a₁ a₂ (perturbedRadius r ζ k ε 0 • polarUnitVec ψ)) =ᶠ[𝓝 0]
      fun ψ ↦ q (perturbedRadius r ζ k ε 0) +
        ε * planarRadialAmp k a₁ a₂ (perturbedRadius r ζ k ε 0) * Real.cos (k * ψ)) := by
  have hR_tend : Tendsto (fun ε ↦ perturbedRadius r ζ k ε 0) (𝓝 0) (𝓝 r) := by
    simpa [perturbedRadius_zero] using
      (hasDerivAt_perturbedRadius_eps r ζ k 0 0).continuousAt.tendsto
  have hR_pos : ∀ᶠ ε in 𝓝 0, 0 < perturbedRadius r ζ k ε 0 := hR_tend (eventually_gt_nhds hr)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hR_pos, hR_tend hq] with ε hRpos hqR
    have hpt : perturbedCurve r ζ k ε 0 ≠ 0 := by
      intro h
      have hnorm : ‖perturbedCurve r ζ k ε 0‖ = 0 := by simp [h]
      rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one,
        Real.norm_of_nonneg hRpos.le] at hnorm
      exact hRpos.ne' hnorm
    have hnorm : ‖perturbedCurve r ζ k ε 0‖ = perturbedRadius r ζ k ε 0 := by
      rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
    have hq_norm : HasDerivAt q (q' ‖perturbedCurve r ζ k ε 0‖) ‖perturbedCurve r ζ k ε 0‖ := by
      rw [hnorm]; exact hqR
    have hq_grad := hasGradientAt_comp_norm hpt hq_norm
    have hm_diff := (harmonicAt_planarHarmonicMode k a₁ a₂ hpt).1.differentiableAt (by norm_num)
    exact hq_grad.differentiableAt.add (hm_diff.const_mul ε)
  · filter_upwards [hR_pos] with ε hRpos
    filter_upwards [eventually_gt_nhds hRpos] with s hs
    have hnorm : ‖s • polarUnitVec 0‖ = s := by
      rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hs.le]
    rw [hnorm, planarHarmonicMode_polar k a₁ a₂ s 0]; ring
  · filter_upwards [hR_pos] with ε hRpos
    refine Eventually.of_forall fun ψ ↦ ?_
    dsimp only
    have hnorm : ‖perturbedRadius r ζ k ε 0 • polarUnitVec ψ‖ = perturbedRadius r ζ k ε 0 := by
      rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
    rw [hnorm, planarHarmonicMode_polar k a₁ a₂ _ ψ]; ring

private lemma deriv_planarRadialPert_eval_zero {q : ℝ → ℝ} {q' r ζ : ℝ} {k : ℕ} {a₁ a₂ : ℝ}
    (hr : 0 < r) (hq : HasDerivAt q q' r) :
    deriv (fun ε ↦ q ‖perturbedCurve r ζ k ε 0‖ +
      ε * planarHarmonicMode k a₁ a₂ (perturbedCurve r ζ k ε 0)) 0 =
      q' * ζ + planarRadialAmp k a₁ a₂ r := by
  have hR_tend : Tendsto (fun ε ↦ perturbedRadius r ζ k ε 0) (𝓝 0) (𝓝 r) := by
    simpa [perturbedRadius_zero] using
      (hasDerivAt_perturbedRadius_eps r ζ k 0 0).continuousAt.tendsto
  have hev : (fun ε ↦ q ‖perturbedCurve r ζ k ε 0‖ +
      ε * planarHarmonicMode k a₁ a₂ (perturbedCurve r ζ k ε 0)) =ᶠ[𝓝 0]
      fun ε ↦ perturbedEval q (planarRadialAmp k a₁ a₂) r ζ k ε 0 := by
    filter_upwards [hR_tend (eventually_gt_nhds hr)] with ε hRpos
    have hnorm : ‖perturbedCurve r ζ k ε 0‖ = perturbedRadius r ζ k ε 0 := by
      rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
    rw [hnorm, perturbedCurve_def, planarHarmonicMode_polar k a₁ a₂ _ 0,
      perturbedEval_def]
    simp
  have hcont : ContinuousAt (planarRadialAmp k a₁ a₂) r :=
    (hasDerivAt_planarRadialAmp k a₁ a₂ hr.ne').continuousAt
  rw [hev.deriv_eq, (hasDerivAt_perturbedEval_zero hq hcont ζ k 0).deriv]
  simp

private lemma hasDerivAt_nhds_radialOxygenOuterBranch (lam rn rp : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialOxygenOuterBranch lam rn rp)
      (radialOxygenOuterDeriv lam rn rp s) s :=
  (eventually_gt_nhds hr).mono fun _ hs ↦ hasDerivAt_radialOxygenOuterBranch lam rn rp hs.ne'

private lemma hasDerivAt_nhds_radialOxygenAnnulusBranch (lam rn rp : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialOxygenAnnulusBranch lam rn rp)
      (radialOxygenAnnulusDeriv lam rn s) s :=
  (eventually_gt_nhds hr).mono fun _ hs ↦ hasDerivAt_radialOxygenAnnulusBranch lam rn rp hs.ne'

private lemma hasDerivAt_nhds_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (planarRadialAmp k a₁ a₂)
      (deriv (planarRadialAmp k a₁ a₂) s) s :=
  (eventually_gt_nhds hr).mono fun s hs ↦ by
    rw [(hasDerivAt_planarRadialAmp k a₁ a₂ hs.ne').deriv]
    exact hasDerivAt_planarRadialAmp k a₁ a₂ hs.ne'

private lemma deriv_continuousAt_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (deriv (planarRadialAmp k a₁ a₂)) r := by
  have hev : deriv (planarRadialAmp k a₁ a₂) =ᶠ[𝓝 r]
      fun s ↦ (k : ℝ) * (a₁ * s ^ (k - 1) - a₂ / s ^ (k + 1)) :=
    (eventually_gt_nhds hr).mono fun s hs ↦ deriv_planarRadialAmp k a₁ a₂ hs.ne'
  have hc : ContinuousAt (fun s : ℝ ↦ (k : ℝ) * (a₁ * s ^ (k - 1) - a₂ / s ^ (k + 1))) r :=
    continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.pow (k - 1))).sub
      (continuousAt_const.div (continuousAt_id.pow (k + 1)) (pow_ne_zero (k + 1) hr.ne')))
  exact hc.congr hev.symm

/-- **2D Planar Harmonic Perturbation Response Theorem**: derives the inner interface
perturbation ratios directly from genuine 2D perturbed harmonic oxygen fields
`c^(i) + ε · planarHarmonicMode` satisfying interface continuity, normal-flux continuity, outer
Dirichlet boundary condition on `‖x‖ = 1`, and oxygen threshold conditions along `perturbedCurve`.
-/
theorem oxygen_perturbation_response_planar {par : TumorParams} (hpar : par.IsPositive)
    {k : ℕ} (hk : 1 ≤ k) {rn rq rp : ℝ}
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ}
    (houter : ∀ᶠ ε in 𝓝 0, radialOxygenOuterBranch par.lam rn rp ‖(1 : ℝ) • polarUnitVec 0‖ +
      ε * planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0) = par.cOut)
    (hcont_rp :
      deriv (fun ε ↦ radialOxygenOuterBranch par.lam rn rp ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k a1Ext a2Ext (perturbedCurve rp alphaP k ε 0)) 0 =
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k a1P a2P (perturbedCurve rp alphaP k ε 0)) 0)
    (hcont_rq :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1P a2P (perturbedCurve rq alphaQ k ε 0)) 0 =
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rq alphaQ k ε 0)) 0)
    (hcont_rn :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rn alphaN k ε 0)) 0 =
      deriv (fun ε ↦ par.kappaDeath +
        ε * planarHarmonicMode k a1N 0 (perturbedCurve rn alphaN k ε 0)) 0)
    (hflux_rp :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenOuterBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Ext a2Ext x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1P a2P x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0)
    (hflux_rq :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1P a2P x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Q a2Q x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0)
    (hflux_rn :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Q a2Q x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ par.kappaDeath +
        ε * planarHarmonicMode k a1N 0 x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0)
    (hthresh_rq :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rq alphaQ k ε 0)) 0 = 0)
    (hthresh_rn :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rn alphaN k ε 0)) 0 = 0) :
    alphaQ = alphaQRatio k rn rq rp * alphaP ∧ alphaN = alphaNRatio k rn rp * alphaP := by
  have hrq : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq.trans hrqp
  have houter_amp : planarRadialAmp k a1Ext a2Ext 1 = 0 := by
    have hd : deriv (fun ε ↦ radialOxygenOuterBranch par.lam rn rp ‖(1 : ℝ) • polarUnitVec 0‖ +
        ε * planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0)) 0 = 0 := by
      rw [EventuallyEq.deriv_eq houter, deriv_const']
    have hd2 : HasDerivAt (fun ε ↦
        radialOxygenOuterBranch par.lam rn rp ‖(1 : ℝ) • polarUnitVec 0‖ +
          ε * planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0))
        (planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0))).const_add
        (radialOxygenOuterBranch par.lam rn rp ‖(1 : ℝ) • polarUnitVec 0‖)
    rw [hd2.deriv, planarHarmonicMode_polar k a1Ext a2Ext 1 0, mul_zero,
      Real.cos_zero, mul_one] at hd
    exact hd
  rw [deriv_planarRadialPert_eval_zero hrp_pos
      (hasDerivAt_radialOxygenOuterBranch par.lam rn rp hrp_pos.ne'),
    deriv_planarRadialPert_eval_zero hrp_pos
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrp_pos.ne')] at hcont_rp
  rw [deriv_planarRadialPert_eval_zero hrq
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrq.ne'),
    deriv_planarRadialPert_eval_zero hrq
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrq.ne')] at hcont_rq
  rw [deriv_planarRadialPert_eval_zero hrn
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrn.ne'),
    deriv_planarRadialPert_eval_zero hrn (hasDerivAt_const rn par.kappaDeath)] at hcont_rn
  have hcont_rp' : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp := by
    have hdiff_d : radialOxygenOuterDeriv par.lam rn rp rp =
        radialOxygenAnnulusDeriv par.lam rn rp := by
      rw [radialOxygenOuterDeriv_def, radialOxygenAnnulusDeriv_def]
    rw [hdiff_d] at hcont_rp
    linarith
  have hcont_rq' : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq := by linarith
  have hcont_rn' : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn := by
    rw [radialOxygenAnnulusDeriv_self] at hcont_rn; linarith
  have hth_rq' :
      alphaQ * radialOxygenAnnulusDeriv par.lam rn rq + planarRadialAmp k a1Q a2Q rq = 0 := by
    rw [deriv_planarRadialPert_eval_zero hrq
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrq.ne')] at hthresh_rq
    linarith
  have hth_rn' :
      alphaN * radialOxygenAnnulusDeriv par.lam rn rn + planarRadialAmp k a1Q a2Q rn = 0 := by
    rw [deriv_planarRadialPert_eval_zero hrn
      (hasDerivAt_radialOxygenAnnulusBranch par.lam rn rp hrn.ne')] at hthresh_rn
    linarith
  obtain ⟨hExt_diff, hExt_rad, hExt_ang⟩ := planarRadialPert_conds (k := k) (a₁ := a1Ext)
    (a₂ := a2Ext) (ζ := alphaP) hrp_pos
    (hasDerivAt_nhds_radialOxygenOuterBranch par.lam rn rp hrp_pos)
  obtain ⟨hP_diff_rp, hP_rad_rp, hP_ang_rp⟩ := planarRadialPert_conds (k := k) (a₁ := a1P)
    (a₂ := a2P) (ζ := alphaP) hrp_pos
    (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrp_pos)
  obtain ⟨hP_diff_rq, hP_rad_rq, hP_ang_rq⟩ := planarRadialPert_conds (k := k) (a₁ := a1P)
    (a₂ := a2P) (ζ := alphaQ) hrq (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrq)
  obtain ⟨hQ_diff_rq, hQ_rad_rq, hQ_ang_rq⟩ := planarRadialPert_conds (k := k) (a₁ := a1Q)
    (a₂ := a2Q) (ζ := alphaQ) hrq (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrq)
  obtain ⟨hQ_diff_rn, hQ_rad_rn, hQ_ang_rn⟩ := planarRadialPert_conds (k := k) (a₁ := a1Q)
    (a₂ := a2Q) (ζ := alphaN) hrn (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrn)
  obtain ⟨hN_diff_rn, hN_rad_rn, hN_ang_rn⟩ := planarRadialPert_conds
    (q := fun _ ↦ par.kappaDeath) (q' := fun _ ↦ 0) (k := k) (a₁ := a1N) (a₂ := 0)
    (ζ := alphaN) hrn (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _)
  have hj_rp := perturbation_flux_continuity_of_gradient (d₁ := 1) (d₂ := 1) hrp_pos
    (hasDerivAt_nhds_radialOxygenOuterBranch par.lam rn rp hrp_pos)
    (hasDerivAt_radialOxygenOuterDeriv par.lam rn rp hrp_pos.ne')
    (hasDerivAt_nhds_planarRadialAmp k a1Ext a2Ext hrp_pos)
    (deriv_continuousAt_planarRadialAmp k a1Ext a2Ext hrp_pos)
    (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrp_pos)
    (hasDerivAt_radialOxygenAnnulusDeriv par.lam rn hrp_pos.ne')
    (hasDerivAt_nhds_planarRadialAmp k a1P a2P hrp_pos)
    (deriv_continuousAt_planarRadialAmp k a1P a2P hrp_pos)
    hExt_diff hExt_rad hExt_ang hP_diff_rp hP_rad_rp hP_ang_rp
    (by simpa only [one_mul] using hflux_rp) (by simp)
  have hj_rq := perturbation_flux_continuity_of_gradient (d₁ := 1) (d₂ := 1) hrq
    (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrq)
    (hasDerivAt_radialOxygenAnnulusDeriv par.lam rn hrq.ne')
    (hasDerivAt_nhds_planarRadialAmp k a1P a2P hrq)
    (deriv_continuousAt_planarRadialAmp k a1P a2P hrq)
    (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrq)
    (hasDerivAt_radialOxygenAnnulusDeriv par.lam rn hrq.ne')
    (hasDerivAt_nhds_planarRadialAmp k a1Q a2Q hrq)
    (deriv_continuousAt_planarRadialAmp k a1Q a2Q hrq)
    hP_diff_rq hP_rad_rq hP_ang_rq hQ_diff_rq hQ_rad_rq hQ_ang_rq
    (by simpa only [one_mul] using hflux_rq) (by simp)
  have hj_rn := perturbation_flux_continuity_of_gradient (d₁ := 1) (d₂ := 1) hrn
    (hasDerivAt_nhds_radialOxygenAnnulusBranch par.lam rn rp hrn)
    (hasDerivAt_radialOxygenAnnulusDeriv par.lam rn hrn.ne')
    (hasDerivAt_nhds_planarRadialAmp k a1Q a2Q hrn)
    (deriv_continuousAt_planarRadialAmp k a1Q a2Q hrn)
    (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _)
    (hasDerivAt_const rn (0 : ℝ))
    (hasDerivAt_nhds_planarRadialAmp k a1N 0 hrn)
    (deriv_continuousAt_planarRadialAmp k a1N 0 hrn)
    hQ_diff_rn hQ_rad_rn hQ_ang_rn hN_diff_rn hN_rad_rn hN_ang_rn
    (by simpa only [one_mul] using hflux_rn) (by simp)
  simp only [one_mul] at hj_rp hj_rq hj_rn
  have hd_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = par.lam * alphaP := by
    have hjump := radialOxygen_secondDeriv_jump_rp par.lam rn hrp_pos.ne'
    linear_combination hj_rp + alphaP * hjump
  have hd_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q a2Q) rq = 0 := by linarith
  have hd_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -par.lam * alphaN := by
    have hjump := radialOxygen_secondDeriv_jump_rn par.lam hrn.ne'
    linear_combination hj_rn + alphaN * hjump
  exact oxygen_perturbation_response hk hpar.lam_pos.ne' hrn hrnq hrqp hrp
    houter_amp hcont_rp' hcont_rq' hcont_rn' hd_rp hd_rq hd_rn hth_rq' hth_rn'

end LemmaA3

/-! ### 4. Constructive Existence and Positivity Witnesses -/

section ExistenceAndWitnesses

/-- **Constructive existence of oxygen perturbation coefficients (`r_n > 0`)**: for any `k ≥ 1`,
`λ ≠ 0`, `0 < r_n < r_q < r_p < 1`, and outer amplitude `α_p`, there exist harmonic mode
amplitudes `(a₁^ext, a₂^ext, a₁^p, a₂^p, a₁^q, a₂^q, a₁^n)` and inner amplitudes `α_q, α_n`
satisfying every equation in `oxygen_perturbation_response` simultaneously. -/
theorem oxygen_perturbation_coefficients_exists {k : ℕ} (hk : 1 ≤ k) {lam rn rq rp : ℝ}
    (hlam : lam ≠ 0) (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    (alphaP : ℝ) :
    ∃ a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaQ alphaN : ℝ,
      planarRadialAmp k a1Ext a2Ext 1 = 0 ∧
      planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp ∧
      planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq ∧
      planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn ∧
      deriv (planarRadialAmp k a1Ext a2Ext) rp -
        deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP ∧
      deriv (planarRadialAmp k a1P a2P) rq -
        deriv (planarRadialAmp k a1Q a2Q) rq = 0 ∧
      deriv (planarRadialAmp k a1Q a2Q) rn -
        deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN ∧
      alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0 ∧
      alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0 ∧
      alphaQ = alphaQRatio k rn rq rp * alphaP ∧
      alphaN = alphaNRatio k rn rp * alphaP := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrq_pos : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have hrp_k_lt : rp ^ k < 1 := pow_lt_one₀ hrp_pos.le hrp hk0
  have hrpk_ne : rp ^ k - 1 / rp ^ k ≠ 0 := by
    have hlt : rp ^ k < 1 / rp ^ k :=
      hrp_k_lt.trans (one_lt_one_div (pow_pos hrp_pos k) hrp_k_lt)
    exact sub_ne_zero.mpr hlt.ne
  have hrn_lt1 : rn ^ (2 * k) < 1 :=
    pow_lt_one₀ hrn.le (hrnq.trans (hrqp.trans hrp)) (by omega)
  have h1rn_ne : 1 - rn ^ (2 * k) ≠ 0 := (sub_pos.mpr hrn_lt1).ne'
  have hrp2k_ne : rp ^ (2 * k) - 1 ≠ 0 :=
    (sub_neg.mpr (pow_lt_one₀ hrp_pos.le hrp (by omega))).ne
  have hdiff_sq : rq ^ 2 - rn ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith) hrnq)).ne'
  let alphaN : ℝ := alphaNRatio k rn rp * alphaP
  let alphaQ : ℝ := alphaQRatio k rn rq rp * alphaP
  let a1Q : ℝ := -(lam * alphaN) / (2 * (k : ℝ) * rn ^ (k - 1))
  let a2Q : ℝ := -a1Q * rn ^ (2 * k)
  let a1Ext : ℝ := planarRadialAmp k a1Q a2Q rp / (rp ^ k - 1 / rp ^ k)
  let a2Ext : ℝ := -a1Ext
  have hβq_rn : planarRadialAmp k a1Q a2Q rn = 0 := by
    have h2k : rn ^ (2 * k) = (rn ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    rw [planarRadialAmp_def, show a2Q = -a1Q * rn ^ (2 * k) from rfl, h2k]
    field_simp [hrn.ne']
    ring
  have hdβq_rn : deriv (planarRadialAmp k a1Q a2Q) rn = -lam * alphaN := by
    have hrnk1 : rn ^ (k + 1) = rn ^ 2 * rn ^ (k - 1) := by
      rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
    have h2k : rn ^ (2 * k) = rn ^ 2 * rn ^ (k - 1) * rn ^ (k - 1) := by
      rw [← pow_add, ← pow_add, show 2 + (k - 1) + (k - 1) = 2 * k by omega]
    rw [deriv_planarRadialAmp k a1Q a2Q hrn.ne', show a2Q = -a1Q * rn ^ (2 * k) from rfl,
      hrnk1, h2k, show a1Q = -(lam * alphaN) / (2 * (k : ℝ) * rn ^ (k - 1)) from rfl]
    field_simp [hk_ne, hrn.ne']
    ring
  have houter : planarRadialAmp k a1Ext a2Ext 1 = 0 := by
    rw [planarRadialAmp_one]; dsimp only [a2Ext]; ring
  have hcont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1Q a2Q rp := by
    rw [(planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.1]
    dsimp only [a1Ext]
    exact div_mul_cancel₀ _ hrpk_ne
  have hval_rp : 2 * (k : ℝ) * planarRadialAmp k a1Q a2Q rp =
      (-lam * rn * alphaN) * (rp / rn) ^ k + (lam * rn * alphaN) * (rn / rp) ^ k := by
    have h := two_mul_natCast_mul_planarRadialAmp_eq k a1Q a2Q hrn.ne' hrp_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h; linear_combination h
  have hder_rp : 2 * (rp * deriv (planarRadialAmp k a1Q a2Q) rp) =
      (-lam * rn * alphaN) * (rp / rn) ^ k - (lam * rn * alphaN) * (rn / rp) ^ k := by
    have h := two_mul_mul_deriv_planarRadialAmp_eq k a1Q a2Q hrn.ne' hrp_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h; linear_combination h
  have hpow_rn2k : (rn / rp) ^ k * rp ^ (2 * k) = (rp / rn) ^ k * rn ^ (2 * k) := by
    have h1 : rp ^ (2 * k) = (rp ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    have h2 : rn ^ (2 * k) = (rn ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    rw [div_pow, div_pow, h1, h2]; field_simp [hrn.ne', hrp_pos.ne']
  have hpow_rp : rn * (rp / rn) ^ k = (rp * rp ^ (k - 1)) / rn ^ (k - 1) := by
    have hrnk : rn ^ k = rn * rn ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hrpk : rp ^ k = rp * rp ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [div_pow, hrnk, hrpk]; field_simp [hrn.ne']
  have halphaN_id : -2 * lam * rn * alphaN * (rp / rn) ^ k * (1 - rn ^ (2 * k)) =
      (rp ^ (2 * k) - 1) * (2 * lam * rp * alphaP) := by
    rw [show -2 * lam * rn * alphaN * (rp / rn) ^ k * (1 - rn ^ (2 * k)) =
      -2 * lam * (rn * (rp / rn) ^ k) * alphaN * (1 - rn ^ (2 * k)) by ring, hpow_rp]
    dsimp only [alphaN]; rw [alphaNRatio_def]
    field_simp [hrn.ne', hrp_pos.ne', h1rn_ne]; ring
  have hcompat : (rp ^ (2 * k) + 1) * (2 * (k : ℝ) * planarRadialAmp k a1Q a2Q rp) -
      (rp ^ (2 * k) - 1) * (2 * (rp * deriv (planarRadialAmp k a1Q a2Q) rp)) =
      (rp ^ (2 * k) - 1) * (2 * lam * rp * alphaP) := by
    rw [hval_rp, hder_rp]
    calc (rp ^ (2 * k) + 1) *
          ((-lam * rn * alphaN) * (rp / rn) ^ k + (lam * rn * alphaN) * (rn / rp) ^ k) -
          (rp ^ (2 * k) - 1) *
          ((-lam * rn * alphaN) * (rp / rn) ^ k - (lam * rn * alphaN) * (rn / rp) ^ k)
        = -2 * lam * rn * alphaN * (rp / rn) ^ k * (1 - rn ^ (2 * k)) := by
          linear_combination 2 * lam * rn * alphaN * hpow_rn2k
      _ = (rp ^ (2 * k) - 1) * (2 * lam * rp * alphaP) := halphaN_id
  have hderiv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1Q a2Q) rp = lam * alphaP := by
    have hExt := (planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.2.2
    rw [hcont_rp] at hExt
    have hmul : 2 * rp * (rp ^ (2 * k) - 1) *
        (deriv (planarRadialAmp k a1Ext a2Ext) rp - deriv (planarRadialAmp k a1Q a2Q) rp) =
        2 * rp * (rp ^ (2 * k) - 1) * (lam * alphaP) := by
      linear_combination 2 * hExt + hcompat
    exact sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero hrp_pos.ne') hrp2k_ne) hmul))
  have hval_rq : 2 * (k : ℝ) * planarRadialAmp k a1Q a2Q rq =
      -(lam * alphaN * (rn * ((rq / rn) ^ k - (rn / rq) ^ k))) := by
    have h2 := two_mul_natCast_mul_planarRadialAmp_eq k a1Q a2Q hrn.ne' hrq_pos.ne'
    simp only [hβq_rn, hdβq_rn] at h2; linear_combination h2
  have hthresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq +
      planarRadialAmp k a1Q a2Q rq = 0 := by
    have hnum : 2 * (k : ℝ) * (alphaQ * radialOxygenAnnulusDeriv lam rn rq +
        planarRadialAmp k a1Q a2Q rq) = 0 := by
      rw [mul_add, hval_rq, ratio_mul_sub_recips hk hrn hrq_pos, radialOxygenAnnulusDeriv_def]
      dsimp only [alphaQ, alphaN]; rw [alphaQRatio_def, alphaNRatio_def,
        show rq ^ k = rq * rq ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]
      field_simp [hk_ne, hrn.ne', hrq_pos.ne', hrp_pos.ne', hdiff_sq, h1rn_ne]; ring
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero two_ne_zero hk_ne)
  refine ⟨a1Ext, a2Ext, a1Q, a2Q, a1Q, a2Q, 0, alphaQ, alphaN,
    houter, hcont_rp, rfl, ?_, hderiv_rp, sub_self _, ?_, hthresh_rq, ?_, rfl, rfl⟩
  · simp [hβq_rn]
  · rw [hdβq_rn, deriv_planarRadialAmp k 0 0 hrn.ne']; ring
  · simp [hβq_rn, radialOxygenAnnulusDeriv_self]

/-- **Constructive existence for `r_n = 0` (`oxygen_perturbation_response_rn_zero`)**. -/
theorem oxygen_perturbation_coefficients_rn_zero_exists {k : ℕ} (hk : 1 ≤ k) {lam rq rp : ℝ}
    (hlam : lam ≠ 0) (hrq : 0 < rq) (hrqp : rq < rp) (hrp : rp < 1) (alphaP : ℝ) :
    ∃ a1Ext a2Ext a1P a2P a1Q alphaQ : ℝ,
      planarRadialAmp k a1Ext a2Ext 1 = 0 ∧
      planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp ∧
      planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q 0 rq ∧
      deriv (planarRadialAmp k a1Ext a2Ext) rp -
        deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP ∧
      deriv (planarRadialAmp k a1P a2P) rq - deriv (planarRadialAmp k a1Q 0) rq = 0 ∧
      alphaQ * radialOxygenAnnulusDeriv lam 0 rq + planarRadialAmp k a1Q 0 rq = 0 ∧
      alphaQ = alphaQRatio k 0 rq rp * alphaP := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrp_pos : 0 < rp := hrq.trans hrqp
  have hrp_k_lt : rp ^ k < 1 := pow_lt_one₀ hrp_pos.le hrp hk0
  have hrpk_ne : rp ^ k - 1 / rp ^ k ≠ 0 := by
    have hlt : rp ^ k < 1 / rp ^ k :=
      hrp_k_lt.trans (one_lt_one_div (pow_pos hrp_pos k) hrp_k_lt)
    exact sub_ne_zero.mpr hlt.ne
  have hrp2k_ne : rp ^ (2 * k) - 1 ≠ 0 :=
    (sub_neg.mpr (pow_lt_one₀ hrp_pos.le hrp (by omega))).ne
  let alphaQ : ℝ := alphaQRatio k 0 rq rp * alphaP
  let a1Q : ℝ := -((1 - rp ^ (2 * k)) * lam * alphaP) / (2 * (k : ℝ) * rp ^ (k - 1))
  let a1Ext : ℝ := planarRadialAmp k a1Q 0 rp / (rp ^ k - 1 / rp ^ k)
  let a2Ext : ℝ := -a1Ext
  have houter : planarRadialAmp k a1Ext a2Ext 1 = 0 := by
    rw [planarRadialAmp_one]; dsimp only [a2Ext]; ring
  have hcont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1Q 0 rp := by
    rw [(planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.1]
    dsimp only [a1Ext]; exact div_mul_cancel₀ _ hrpk_ne
  have hreg : rp * deriv (planarRadialAmp k a1Q 0) rp = (k : ℝ) * planarRadialAmp k a1Q 0 rp :=
    mul_deriv_planarRadialAmp_zero_second k a1Q hrp_pos.ne'
  have hβp_rp : 2 * (k : ℝ) * planarRadialAmp k a1Q 0 rp =
      -(1 - rp ^ (2 * k)) * lam * rp * alphaP := by
    rw [planarRadialAmp_zero_second, show rp ^ k = rp * rp ^ (k - 1) by
      rw [← pow_succ', show k - 1 + 1 = k by omega]]
    dsimp only [a1Q]; field_simp [hk_ne, hrp_pos.ne']
  have hderiv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1Q 0) rp = lam * alphaP := by
    have hExt := (planarRadialAmp_of_at_one_eq_zero houter hrp_pos.ne').2.2.2
    rw [hcont_rp] at hExt
    have hmul : rp * (rp ^ (2 * k) - 1) *
        (deriv (planarRadialAmp k a1Ext a2Ext) rp - deriv (planarRadialAmp k a1Q 0) rp) =
        rp * (rp ^ (2 * k) - 1) * (lam * alphaP) := by
      linear_combination hExt - (rp ^ (2 * k) - 1) * hreg + hβp_rp
    exact sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq (mul_left_cancel₀
      (mul_ne_zero hrp_pos.ne' hrp2k_ne) hmul))
  have hthresh_rq : alphaQ * radialOxygenAnnulusDeriv lam 0 rq +
      planarRadialAmp k a1Q 0 rq = 0 := by
    rw [radialOxygenAnnulusDeriv_rn_zero lam rq hrq.ne', planarRadialAmp_zero_second,
      show rq ^ k = rq * rq ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]
    dsimp only [alphaQ, a1Q]
    rw [alphaQRatio_rn_zero hk hrq.ne']
    field_simp [hlam, hrq.ne', hrp_pos.ne', hk_ne]; ring
  exact ⟨a1Ext, a2Ext, a1Q, 0, a1Q, alphaQ, houter, hcont_rp, rfl, hderiv_rp,
    sub_self _, hthresh_rq, rfl⟩

/-- Concrete non-degenerate positivity witness for `alphaQRatio 2` at `(1/8, 1/4, 1/3)`. -/
theorem alphaQRatio_standard_pos : 0 < alphaQRatio 2 (1 / 8) (1 / 4) (1 / 3) :=
  alphaQRatio_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete non-degenerate positivity witness for `alphaNRatio 2` at `(1/8, 1/3)`. -/
theorem alphaNRatio_standard_pos : 0 < alphaNRatio 2 (1 / 8) (1 / 3) :=
  alphaNRatio_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ExistenceAndWitnesses

end Papers.arxiv_2309_07889

end
