module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.CriticalTime

import Mathlib.Analysis.Convex.Integral

/-!
# Uncentered $\beta$-Variances, Moment Integrability, and Barycenter Relations

Formalizes the $\beta$-moment, barycenter, probability-measure, and $\beta$-variance foundations in
Section 2 of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`, `lines 166–234`, `1918–2102`, `2318–2337`): uncentered
$\beta$-variances $\tilde{V}_z(\beta)$, the variance upper-bound functionals $T^*_{c_4}$,
$T^*_{c_5}$, and the centralized $\beta$-variance bound functional, moment integrability and
barycenter bounds via the normalized probability measure $\mathrm{d}\mu(x) = M^{-1} n_0(x)\,
\mathrm{d}x$, the parallel-axis identity and `\eqref{lowdeux}`, and properties (a)–(c) of
$V_\beta(n_0)$ including `\eqref{lowbeta}`.

## Main declarations

* `Papers.arxiv_2306_07076.pksUncenteredVariance`,
  `Papers.arxiv_2306_07076.pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.pksUpperBoundFive`,
  `Papers.arxiv_2306_07076.pksUpperBoundBetaVariance`:
  uncentered $\beta$-variance $\tilde{V}_z(\beta)$ and variance blow-up time bound functionals.
* `Papers.arxiv_2306_07076.pksProbMeasure`,
  `Papers.arxiv_2306_07076.integrable_rpow_norm_sub_mul_of_le`,
  `Papers.arxiv_2306_07076.integrable_rpow_norm_mul_of_le`,
  `Papers.arxiv_2306_07076.integrable_norm_mul_of_rpow`,
  `Papers.arxiv_2306_07076.integrable_smul_of_rpow`,
  `Papers.arxiv_2306_07076.integrable_norm_sub_rpow_mul`,
  `Papers.arxiv_2306_07076.integral_norm_mul_le_rpow_moment`,
  `Papers.arxiv_2306_07076.norm_barycenter_le_rpow_moment`:
  normalized probability measure, lower-order and centered moment integrability, and barycenter
  norm bounds.
* `Papers.arxiv_2306_07076.pksUncenteredVariance_mono`,
  `Papers.arxiv_2306_07076.pksBetaVariance_mono`,
  `Papers.arxiv_2306_07076.pksBetaVariance_mono_of_two_le`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_le`,
  `Papers.arxiv_2306_07076.pksUncenteredVariance_two_eq`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_eq_secondMoment_sub`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_eq_inf`,
  `Papers.arxiv_2306_07076.pksBetaVariance_inf_bounds_of_one_le`,
  `Papers.arxiv_2306_07076.pksBetaVariance_inf_bounds`:
  monotonicity, parallel-axis identity, and infimum bounds for $\tilde{V}_z(\beta)$ and
  $V_\beta(n_0)$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 1 (`lines 166–234`, `\eqref{bupbdp2}`): `pksBetaVariance_two_eq_secondMoment_sub`.
  * Section 2 (`lines 1918–2060`, `\eqref{lowbeta}`, `\eqref{lowdeux}`):
    `integrable_rpow_norm_sub_mul_of_le`, `integrable_rpow_norm_mul_of_le`,
    `integrable_norm_mul_of_rpow`, `integrable_smul_of_rpow`, `integrable_norm_sub_rpow_mul`,
    `pksProbMeasure`, `integral_norm_mul_le_rpow_moment`, `norm_barycenter_le_rpow_moment`,
    `pksBetaVariance_mono`, `pksBetaVariance_mono_of_two_le`, `pksBetaVariance_two_le`,
    `pksUncenteredVariance_two_eq`, `pksBetaVariance_two_eq_inf`,
    `pksBetaVariance_inf_bounds_of_one_le`, `pksBetaVariance_inf_bounds`
    (note that `lines 2003–2058` state `\eqref{lowbeta}` for $\beta \ge 2$, while the same
    triangle-inequality and Jensen argument holds for all $1 \le \beta$ in
    `pksBetaVariance_inf_bounds_of_one_le` and is specialized to $2 \le \beta$ in
    `pksBetaVariance_inf_bounds`).
  * Section 2 (`corapplica2` definitions & Remark `lines 2065–2102`, `2318–2337`,
    `\eqref{tstarparti2}`, `\eqref{tstarparti3}`, `\eqref{tstarparti}`):
    `pksUncenteredVariance`, `pksUpperBoundFour`, `pksUpperBoundFive`, `pksUpperBoundFive_eq_div`,
    `pksUpperBoundBetaVariance`, `pksUncenteredVariance_mono`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. Uncentered $\beta$-Variance and Variance Upper-Bound Functionals -/

section Definitions

/-- Uncentered normalized $\beta$-variance around $z \in \mathbb{R}^2$:
$\tilde{V}_z(\beta) := \bigl( M^{-1} \int_{\mathbb{R}^2} \|x - z\|^\beta n_0(x)\,\mathrm{d}x
\bigr)^{2/\beta}$. -/
def pksUncenteredVariance (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (β : ℝ) : ℝ :=
  ((∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ β * n₀ x) ^ (2 / β)

theorem pksUncenteredVariance_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    pksUncenteredVariance n₀ z β = ((∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ β * n₀ x) ^ (2 / β) := by rfl

/-- Relationship between `pksBetaVariance` and `pksUncenteredVariance`. -/
theorem pksBetaVariance_eq_uncenteredVariance (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) :
    pksBetaVariance n₀ β = pksUncenteredVariance n₀ (pksVirialBarycenter n₀) β := by
  rw [pksBetaVariance_def, pksUncenteredVariance_def]

@[simp, grind =]
theorem pksUncenteredVariance_two (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksUncenteredVariance n₀ z 2 = (∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ 2 * n₀ x := by
  rw [pksUncenteredVariance_def, div_self two_ne_zero, Real.rpow_one]; simp_rw [Real.rpow_two]

@[simp, grind =]
theorem pksUncenteredVariance_zero_fun {β : ℝ} (hβ : β ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    pksUncenteredVariance 0 z β = 0 := by
  simp [pksUncenteredVariance_def, Real.zero_rpow (div_ne_zero two_ne_zero hβ)]

@[simp, grind =]
theorem pksBetaVariance_two (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksBetaVariance n₀ 2 =
      (∫ x, n₀ x)⁻¹ * ∫ x, ‖x - pksVirialBarycenter n₀‖ ^ 2 * n₀ x := by
  rw [pksBetaVariance_eq_uncenteredVariance, pksUncenteredVariance_two]

/-- Nonnegativity of `pksUncenteredVariance n₀ z β` for a.e. nonnegative `n₀`. -/
theorem pksUncenteredVariance_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (z : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    0 ≤ pksUncenteredVariance n₀ z β := by
  rw [pksUncenteredVariance_def]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (integral_nonneg_of_ae hn₀_nn))
    (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx))) _

/-- Lower boundedness of `{pksUncenteredVariance n₀ z β | z : ℝ²}` for a.e. nonnegative `n₀`. -/
theorem bddBelow_range_pksUncenteredVariance {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (β : ℝ) :
    BddBelow (Set.range fun z ↦ pksUncenteredVariance n₀ z β) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact pksUncenteredVariance_nonneg hn₀_nn z β⟩

/-- Nonnegativity of `pksBetaVariance n₀ β` for a.e. nonnegative `n₀`. -/
theorem pksBetaVariance_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (β : ℝ) : 0 ≤ pksBetaVariance n₀ β := by
  rw [pksBetaVariance_eq_uncenteredVariance]
  exact pksUncenteredVariance_nonneg hn₀_nn (pksVirialBarycenter n₀) β

/-- Finite-variance critical-time upper bound
$T^*_{c_4}(n_0) := V_2(n_0) / (4 \ln(1 + (M - 8\pi)/(2M)))$. -/
def pksUpperBoundFour (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  pksBetaVariance n₀ 2 / (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)))

theorem pksUpperBoundFour_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksUpperBoundFour n₀ =
      pksBetaVariance n₀ 2 / (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by rfl

@[simp, grind =]
theorem pksUpperBoundFour_zero_fun : pksUpperBoundFour 0 = 0 := by
  simp [pksUpperBoundFour_def]

/-- Infimum uncentered $\beta$-variance critical-time upper bound
$T^*_{c_5}(n_0, \beta) := (\inf_{z \in \mathbb{R}^2} \tilde{V}_z(\beta)) /
(4 \ln(1 + (M - 8\pi)/(2M)))$. -/
def pksUpperBoundFive (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) : ℝ :=
  sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) /
    (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)))

theorem pksUpperBoundFive_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) :
    pksUpperBoundFive n₀ β = sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) /
      (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by rfl

@[simp, grind =]
theorem pksUpperBoundFive_zero_fun (β : ℝ) : pksUpperBoundFive 0 β = 0 := by
  simp [pksUpperBoundFive_def]

/-- Factored formula for `pksUpperBoundFive` pulling out `(∫ n₀)^(2/β)`. -/
theorem pksUpperBoundFive_eq_div {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) (β : ℝ) :
    pksUpperBoundFive n₀ β =
      sInf (Set.range fun z ↦ (∫ x, ‖x - z‖ ^ β * n₀ x) ^ (2 / β)) /
        (4 * (∫ x, n₀ x) ^ (2 / β) * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by
  set M := ∫ x, n₀ x; set c := (M ^ (2 / β))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hM (2 / β))
  have hpoint (z : EuclideanSpace ℝ (Fin 2)) :
      pksUncenteredVariance n₀ z β = c * (∫ x, ‖x - z‖ ^ β * n₀ x) ^ (2 / β) := by
    have hint_nn : 0 ≤ ∫ x, ‖x - z‖ ^ β * n₀ x := integral_nonneg_of_ae
      (hn₀_nn.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx)
    rw [pksUncenteredVariance_def, Real.mul_rpow (inv_nonneg.mpr hM.le) hint_nn,
      Real.inv_rpow hM.le]
  let S := Set.range fun z ↦ (∫ x, ‖x - z‖ ^ β * n₀ x) ^ (2 / β)
  let S' := Set.range fun z ↦ pksUncenteredVariance n₀ z β
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ Real.rpow_nonneg
    (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx)) _⟩
  have hsInf_eq : sInf S' = c * sInf S := by
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]; refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨z, rfl⟩; dsimp only; rw [div_le_iff₀' hc_pos, ← hpoint z]
      exact csInf_le (bddBelow_range_pksUncenteredVariance hn₀_nn β) ⟨z, rfl⟩
    · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨z, rfl⟩; dsimp only; rw [hpoint z]
      exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨z, rfl⟩) hc_pos.le
  rw [pksUpperBoundFive_def]
  change sInf S' / (4 * Real.log (1 + (M - 8 * π) / (2 * M))) =
    sInf S / (4 * M ^ (2 / β) * Real.log (1 + (M - 8 * π) / (2 * M)))
  rw [hsInf_eq]; dsimp only [c]; rw [inv_mul_eq_div, div_div]; congr 1; ring

/-- General centralized $\beta$-variance critical-time upper bound
$V_\beta(n_0) / (4 \ln(1 + (M - 8\pi)/(2M)))$. -/
def pksUpperBoundBetaVariance (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) : ℝ :=
  pksBetaVariance n₀ β / (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)))

theorem pksUpperBoundBetaVariance_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) :
    pksUpperBoundBetaVariance n₀ β =
      pksBetaVariance n₀ β /
        (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by rfl

@[simp, grind =]
theorem pksUpperBoundBetaVariance_two (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksUpperBoundBetaVariance n₀ 2 = pksUpperBoundFour n₀ := by
  rw [pksUpperBoundBetaVariance_def, pksUpperBoundFour_def]

@[simp, grind =]
theorem pksUpperBoundBetaVariance_zero_fun (β : ℝ) :
    pksUpperBoundBetaVariance 0 β = 0 := by
  simp [pksUpperBoundBetaVariance_def]

end Definitions

/-! ### 2. Moment Integrability, Probability Measure Jensen Helper, and Barycenter Bounds -/

section MomentsAndBarycenter

private lemma add_rpow_le_two_rpow_sub_one_mul {a b β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 1 ≤ β) :
    (a + b) ^ β ≤ 2 ^ (β - 1) * (a ^ β + b ^ β) := by
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hβ

/-- Lower-order centered moment integrability: for `0 ≤ γ ≤ β`, finite centered `β`-moment and
`Integrable n₀` imply finite centered `γ`-moment. -/
theorem integrable_rpow_norm_sub_mul_of_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (z : EuclideanSpace ℝ (Fin 2)) {β γ : ℝ}
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hβ_int : Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x)) :
    Integrable (fun x ↦ ‖x - z‖ ^ γ * n₀ x) := by
  have hcont : Continuous (fun x ↦ ‖x - z‖ ^ γ) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr hγ
  refine (hn₀_int.norm.add hβ_int.norm).mono'
    (hcont.aestronglyMeasurable.mul hn₀_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  have hpow : ‖x - z‖ ^ γ ≤ 1 + ‖x - z‖ ^ β := by
    rcases le_or_gt ‖x - z‖ 1 with hle | hgt
    · exact (Real.rpow_le_one (norm_nonneg _) hle hγ).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hγβ).trans (le_add_of_nonneg_left zero_le_one)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖x - z‖ ^ γ * ‖n₀ x‖ ≤ (1 + ‖x - z‖ ^ β) * ‖n₀ x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖n₀ x‖ + ‖‖x - z‖ ^ β * n₀ x‖ := by
        rw [add_mul, one_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Lower-order moment integrability: for `0 ≤ γ ≤ β`, finite `β`-moment and `Integrable n₀`
imply finite `γ`-moment. -/
theorem integrable_rpow_norm_mul_of_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {β γ : ℝ} (hγ : 0 ≤ γ) (hγβ : γ ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    Integrable (fun x ↦ ‖x‖ ^ γ * n₀ x) := by
  have hβ' : Integrable (fun x ↦ ‖x - 0‖ ^ β * n₀ x) := by simpa only [sub_zero] using hβ_int
  simpa only [sub_zero] using integrable_rpow_norm_sub_mul_of_le hn₀_int 0 hγ hγβ hβ'

/-- First-moment integrability from a `β`-moment with `1 ≤ β`. -/
theorem integrable_norm_mul_of_rpow {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    Integrable (fun x ↦ ‖x‖ * n₀ x) := by
  simpa only [Real.rpow_one] using integrable_rpow_norm_mul_of_le hn₀_int zero_le_one hβ hβ_int

/-- Bochner integrability of `x ↦ n₀ x • x` from a `β`-moment with `1 ≤ β`. -/
theorem integrable_smul_of_rpow {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    Integrable (fun x ↦ n₀ x • x) := by
  refine (integrable_norm_mul_of_rpow hn₀_int hβ hβ_int).norm.mono'
    (hn₀_int.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, mul_comm]

/-- Centered `β`-moment integrability at arbitrary center `z : ℝ²` from a `β`-moment with
`1 ≤ β`. -/
theorem integrable_norm_sub_rpow_mul {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x) := by
  have hβ_nn : 0 ≤ β := zero_le_one.trans hβ
  have hcont : Continuous (fun x ↦ ‖x - z‖ ^ β) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr hβ_nn
  refine ((hβ_int.norm.add (hn₀_int.norm.const_mul (‖z‖ ^ β))).const_mul (2 ^ (β - 1))).mono'
    (hcont.aestronglyMeasurable.mul hn₀_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  have htri : ‖x - z‖ ^ β ≤ 2 ^ (β - 1) * (‖x‖ ^ β + ‖z‖ ^ β) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x z) hβ_nn).trans
      (add_rpow_le_two_rpow_sub_one_mul (norm_nonneg x) (norm_nonneg z) hβ)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖x - z‖ ^ β * ‖n₀ x‖ ≤ (2 ^ (β - 1) * (‖x‖ ^ β + ‖z‖ ^ β)) * ‖n₀ x‖ :=
        mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    _ = 2 ^ (β - 1) * (‖‖x‖ ^ β * n₀ x‖ + ‖z‖ ^ β * ‖n₀ x‖) := by
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; ring

/-- Normalized probability measure $\mathrm{d}\mu(x) := M^{-1} n_0(x)\,\mathrm{d}x$ on
$\mathbb{R}^2$. -/
def pksProbMeasure (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal ((∫ y, n₀ y)⁻¹ * n₀ x)

theorem pksProbMeasure_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksProbMeasure n₀ =
      volume.withDensity fun x ↦ ENNReal.ofReal ((∫ y, n₀ y)⁻¹ * n₀ x) := by rfl

@[simp]
theorem pksProbMeasure_zero_fun : pksProbMeasure 0 = 0 := by
  simp [pksProbMeasure_def]

private lemma aemeasurable_pksProbDensity {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) :
    AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal ((∫ y, n₀ y)⁻¹ * n₀ x)) volume :=
  (aemeasurable_const.mul hn₀_int.aemeasurable).ennreal_ofReal

/-- For a.e. nonnegative `n₀ ∈ L¹(ℝ²)` of positive total mass `M = ∫ n₀`, `pksProbMeasure n₀` is a
probability measure. -/
theorem isProbabilityMeasure_pksProbMeasure {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) :
    IsProbabilityMeasure (pksProbMeasure n₀) := by
  set M := ∫ x, n₀ x; refine ⟨?_⟩
  rw [pksProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hn₀_int.const_mul M⁻¹)
      (hn₀_nn.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hM.le) hx),
    integral_const_mul, inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]

/-- Integrability with respect to `pksProbMeasure n₀` is equivalent to weighted Lebesgue
integrability against `n₀`. -/
theorem integrable_pksProbMeasure_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable g (pksProbMeasure n₀) ↔ Integrable (fun x ↦ g x * n₀ x) := by
  set M := ∫ x, n₀ x
  rw [pksProbMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_pksProbDensity hn₀_int) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun x ↦ (ENNReal.ofReal ((∫ y, n₀ y)⁻¹ * n₀ x)).toReal • g x) =ᵐ[volume]
      fun x ↦ M⁻¹ * (g x * n₀ x) := hn₀_nn.mono fun x hx ↦ by
    dsimp only at hx ⊢
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM.le) hx)]; ring
  rw [integrable_congr hae, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hM.ne'))]

/-- Bochner integral against `pksProbMeasure n₀` equals the normalized weighted Lebesgue integral
`M⁻¹ ∫ g(x) n₀(x) dx`. -/
theorem integral_pksProbMeasure_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, g x ∂(pksProbMeasure n₀) = (∫ x, n₀ x)⁻¹ * ∫ x, g x * n₀ x := by
  set M := ∫ x, n₀ x
  rw [pksProbMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_pksProbDensity hn₀_int) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g,
    ← integral_const_mul]
  refine integral_congr_ae (hn₀_nn.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM.le) hx)]; ring

private lemma integral_rpow_norm_sub_rpow_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {γ β : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x)) :
    ((∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ γ * n₀ x) ^ (β / γ) ≤
      (∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ β * n₀ x := by
  set μ := pksProbMeasure n₀
  have : IsProbabilityMeasure μ := isProbabilityMeasure_pksProbMeasure hn₀_int hn₀_nn hM
  set p := β / γ; have hp : 1 ≤ p := (one_le_div hγ).mpr hγβ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - z‖ ^ γ
  have hfi : Integrable f μ := (integrable_pksProbMeasure_iff hn₀_int hn₀_nn hM f).mpr
    (integrable_rpow_norm_sub_mul_of_le hn₀_int z hγ.le hγβ hβ_int)
  have hcomp_pt (x : EuclideanSpace ℝ (Fin 2)) : f x ^ p = ‖x - z‖ ^ β := by
    dsimp only [f, p]; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hγ.ne']
  have hgi : Integrable ((fun r : ℝ ↦ r ^ p) ∘ f) μ := by
    have heq : ((fun r : ℝ ↦ r ^ p) ∘ f) = fun x ↦ ‖x - z‖ ^ β := funext hcomp_pt
    rw [heq]; exact (integrable_pksProbMeasure_iff hn₀_int hn₀_nn hM _).mpr hβ_int
  have hj := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp)) isClosed_Ici
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) γ) hfi hgi
  have hcomp_eq : (fun x ↦ f x ^ p) = fun x ↦ ‖x - z‖ ^ β := funext hcomp_pt
  change (∫ x, f x ∂μ) ^ p ≤ ∫ x, (fun x ↦ f x ^ p) x ∂μ at hj
  rwa [hcomp_eq, integral_pksProbMeasure_eq hn₀_int hn₀_nn hM f,
    integral_pksProbMeasure_eq hn₀_int hn₀_nn hM (fun x ↦ ‖x - z‖ ^ β)] at hj

/-- **First-moment bound by $\beta$-moment:** for `1 ≤ β` and nonnegative `n₀ ∈ L¹(ℝ²)` of
positive mass `M`, `M⁻¹ ∫ ‖x‖ n₀(x) dx ≤ (M⁻¹ ∫ ‖x‖^β n₀(x) dx)^(1/β)`. -/
theorem integral_norm_mul_le_rpow_moment {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) {β : ℝ}
    (hβ : 1 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    (∫ x, n₀ x)⁻¹ * ∫ x, ‖x‖ * n₀ x ≤ ((∫ x, n₀ x)⁻¹ * ∫ x, ‖x‖ ^ β * n₀ x) ^ (1 / β) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hβ' : Integrable (fun x ↦ ‖x - 0‖ ^ β * n₀ x) := by simpa only [sub_zero] using hβ_int
  have hj := integral_rpow_norm_sub_rpow_le hn₀_int hn₀_nn hM 0 zero_lt_one hβ hβ'
  simp only [sub_zero, Real.rpow_one, div_one] at hj
  have hbase_nn : 0 ≤ (∫ x, n₀ x)⁻¹ * ∫ x, ‖x‖ * n₀ x := mul_nonneg (inv_nonneg.mpr hM.le)
    (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦ mul_nonneg (norm_nonneg _) hx))
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hj (one_div_nonneg.mpr hβ_pos.le)
  rwa [← Real.rpow_mul hbase_nn, mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at hr

/-- **Barycenter norm bound:** for `1 ≤ β` and nonnegative `n₀ ∈ L¹(ℝ²)` of positive mass `M`
with finite `β`-moment, `‖B₀‖ ≤ (M⁻¹ ∫ ‖x‖^β n₀(x) dx)^(1/β)`. -/
theorem norm_barycenter_le_rpow_moment {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) {β : ℝ}
    (hβ : 1 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    ‖pksVirialBarycenter n₀‖ ≤ ((∫ x, n₀ x)⁻¹ * ∫ x, ‖x‖ ^ β * n₀ x) ^ (1 / β) := by
  have hB : ‖pksVirialBarycenter n₀‖ ≤ (∫ x, n₀ x)⁻¹ * ∫ x, ‖x‖ * n₀ x := by
    rw [pksVirialBarycenter_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (hn₀_nn.mono fun x hx ↦ ?_))) (inv_nonneg.mpr hM.le)
    dsimp only at hx ⊢; rw [norm_smul, Real.norm_of_nonneg hx, mul_comm]
  exact hB.trans (integral_norm_mul_le_rpow_moment hn₀_int hn₀_nn hM hβ hβ_int)

end MomentsAndBarycenter

/-! ### 3. Monotonicity, Parallel-Axis Identity, and Infimum Relations for $V_\beta$ -/

section VarianceProperties

/-- **Monotonicity of uncentered $\beta$-variance:** for `0 < γ ≤ β` and nonnegative `n₀ ∈ L¹(ℝ²)`
of positive mass with finite centered `β`-moment around `z`,
`pksUncenteredVariance n₀ z γ ≤ pksUncenteredVariance n₀ z β`. -/
theorem pksUncenteredVariance_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {γ β : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x)) :
    pksUncenteredVariance n₀ z γ ≤ pksUncenteredVariance n₀ z β := by
  have hβ_pos : 0 < β := hγ.trans_le hγβ
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hj := integral_rpow_norm_sub_rpow_le hn₀_int hn₀_nn hM z hγ hγβ hβ_int
  have hbase_nn : 0 ≤ (∫ x, n₀ x)⁻¹ * ∫ x, ‖x - z‖ ^ γ * n₀ x :=
    mul_nonneg (inv_nonneg.mpr hM.le) (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx))
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hj (div_nonneg zero_le_two hβ_pos.le)
  rw [← Real.rpow_mul hbase_nn, show β / γ * (2 / β) = 2 / γ by field_simp] at hr
  rwa [pksUncenteredVariance_def, pksUncenteredVariance_def]

/-- **Monotonicity of centralized $\beta$-variance on `(0, ∞)`:** for `0 < β ≤ γ` and
nonnegative `n₀ ∈ L¹(ℝ²)` of positive mass with finite `γ`-moment around `B₀`,
`pksBetaVariance n₀ β ≤ pksBetaVariance n₀ γ`. -/
theorem pksBetaVariance_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ)
    (hγ_int : Integrable (fun x ↦ ‖x - pksVirialBarycenter n₀‖ ^ γ * n₀ x)) :
    pksBetaVariance n₀ β ≤ pksBetaVariance n₀ γ := by
  rw [pksBetaVariance_eq_uncenteredVariance, pksBetaVariance_eq_uncenteredVariance]
  exact pksUncenteredVariance_mono hn₀_int hn₀_nn hM (pksVirialBarycenter n₀) hβ hβγ hγ_int

/-- **Monotonicity of $\beta$-variance for $\beta \ge 2$:** for `2 ≤ β ≤ γ` and nonnegative
`n₀ ∈ L¹(ℝ²)` of positive mass with finite `γ`-moment,
`pksBetaVariance n₀ β ≤ pksBetaVariance n₀ γ`. -/
theorem pksBetaVariance_mono_of_two_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    {β γ : ℝ} (hβ : 2 ≤ β) (hβγ : β ≤ γ) (hγ_int : Integrable (fun x ↦ ‖x‖ ^ γ * n₀ x)) :
    pksBetaVariance n₀ β ≤ pksBetaVariance n₀ γ :=
  pksBetaVariance_mono hn₀_int hn₀_nn hM (by linarith) hβγ
    (integrable_norm_sub_rpow_mul hn₀_int (by linarith) hγ_int (pksVirialBarycenter n₀))

/-- **Second-variance lower bound:** for `2 ≤ β` and nonnegative `n₀ ∈ L¹(ℝ²)` of positive
mass with finite `β`-moment, `pksBetaVariance n₀ 2 ≤ pksBetaVariance n₀ β`. -/
theorem pksBetaVariance_two_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    {β : ℝ} (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    pksBetaVariance n₀ 2 ≤ pksBetaVariance n₀ β :=
  pksBetaVariance_mono_of_two_le hn₀_int hn₀_nn hM le_rfl hβ hβ_int

/-- **Parallel-axis identity for `β = 2`:**
`pksUncenteredVariance n₀ z 2 = pksBetaVariance n₀ 2 + ‖z - pksVirialBarycenter n₀‖ ^ 2`. -/
theorem pksUncenteredVariance_two_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : ∫ x, n₀ x ≠ 0)
    (h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (z : EuclideanSpace ℝ (Fin 2)) :
    pksUncenteredVariance n₀ z 2 = pksBetaVariance n₀ 2 + ‖z - pksVirialBarycenter n₀‖ ^ 2 := by
  set M := ∫ x, n₀ x; set B₀ := pksVirialBarycenter n₀
  have h2_rpow : Integrable (fun x ↦ ‖x‖ ^ (2 : ℝ) * n₀ x) := by
    simpa only [Real.rpow_two] using h2_int
  have hsmul_int := integrable_smul_of_rpow hn₀_int (by norm_num : (1 : ℝ) ≤ 2) h2_rpow
  have hsub2_int : Integrable (fun x ↦ ‖x - B₀‖ ^ 2 * n₀ x) := by
    simpa only [Real.rpow_two] using
      integrable_norm_sub_rpow_mul hn₀_int (by norm_num : (1 : ℝ) ≤ 2) h2_rpow B₀
  have hdiff_int : Integrable (fun x ↦ n₀ x • (x - B₀)) := by
    have hnorm := integrable_norm_mul_of_rpow hn₀_int (by norm_num : (1 : ℝ) ≤ 2) h2_rpow
    refine (hnorm.norm.add (hn₀_int.norm.const_mul ‖B₀‖)).mono'
      (hn₀_int.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    change ‖n₀ x • (x - B₀)‖ ≤ ‖‖x‖ * n₀ x‖ + ‖B₀‖ * ‖n₀ x‖
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    calc |n₀ x| * ‖x - B₀‖ ≤ |n₀ x| * (‖x‖ + ‖B₀‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le x B₀) (abs_nonneg _)
      _ = ‖x‖ * |n₀ x| + ‖B₀‖ * |n₀ x| := by ring
  have hdiff_zero : ∫ x, n₀ x • (x - B₀) = 0 := by
    have hsub_eq : (fun x ↦ n₀ x • (x - B₀)) = fun x ↦ n₀ x • x - n₀ x • B₀ :=
      funext fun x ↦ smul_sub (n₀ x) x B₀
    rw [hsub_eq, integral_sub hsmul_int (hn₀_int.smul_const B₀), integral_smul_const]
    have hMB : M • B₀ = ∫ x, n₀ x • x := by
      dsimp only [B₀]; rw [pksVirialBarycenter_def, smul_smul, mul_inv_cancel₀ hM, one_smul]
    change (∫ x, n₀ x • x) - M • B₀ = 0; rw [hMB, sub_self]
  have hcross_eq : (fun x ↦ 2 * ⟪x - B₀, B₀ - z⟫_ℝ * n₀ x) =
      fun x ↦ 2 * (innerSL ℝ (B₀ - z)) (n₀ x • (x - B₀)) := funext fun x ↦ by
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]; ring
  have hcross_int : Integrable (fun x ↦ 2 * ⟪x - B₀, B₀ - z⟫_ℝ * n₀ x) := by
    rw [hcross_eq]; exact ((innerSL ℝ (B₀ - z)).integrable_comp hdiff_int).const_mul 2
  have hcross_zero : ∫ x, 2 * ⟪x - B₀, B₀ - z⟫_ℝ * n₀ x = 0 := by
    rw [hcross_eq, integral_const_mul, ContinuousLinearMap.integral_comp_comm _ hdiff_int,
      hdiff_zero, map_zero, mul_zero]
  have hexpand : (fun x ↦ ‖x - z‖ ^ 2 * n₀ x) =
      fun x ↦ (‖x - B₀‖ ^ 2 * n₀ x + 2 * ⟪x - B₀, B₀ - z⟫_ℝ * n₀ x) + ‖z - B₀‖ ^ 2 * n₀ x :=
    funext fun x ↦ by
      rw [show x - z = (x - B₀) + (B₀ - z) by abel, norm_add_sq_real, norm_sub_rev B₀ z]; ring
  have h12 : Integrable (fun x ↦ ‖x - B₀‖ ^ 2 * n₀ x + 2 * ⟪x - B₀, B₀ - z⟫_ℝ * n₀ x) :=
    hsub2_int.add hcross_int
  rw [pksUncenteredVariance_two, pksBetaVariance_two, hexpand,
    integral_add h12 (hn₀_int.const_mul _),
    integral_add hsub2_int hcross_int, hcross_zero, add_zero, integral_const_mul, mul_add]
  dsimp only [B₀]; rw [show (∫ x, n₀ x) = M from rfl]; field_simp

/-- **Second-moment variance identity:**
`pksBetaVariance n₀ 2 = M⁻¹ ∫ ‖x‖^2 n₀(x) dx - ‖B₀‖^2`. -/
theorem pksBetaVariance_two_eq_secondMoment_sub {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : ∫ x, n₀ x ≠ 0)
    (h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) :
    pksBetaVariance n₀ 2 =
      (∫ x, n₀ x)⁻¹ * (∫ x, ‖x‖ ^ 2 * n₀ x) - ‖pksVirialBarycenter n₀‖ ^ 2 := by
  have h := pksUncenteredVariance_two_eq hn₀_int hM h2_int 0
  rw [pksUncenteredVariance_two, zero_sub, norm_neg] at h
  simp only [sub_zero] at h; linarith

/-- **Infimum equivalence for `β = 2`:**
`sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z 2) = pksBetaVariance n₀ 2`. -/
theorem pksBetaVariance_two_eq_inf {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : ∫ x, n₀ x ≠ 0)
    (h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) :
    sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z 2) = pksBetaVariance n₀ 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨pksBetaVariance n₀ 2, ?_⟩ ⟨pksVirialBarycenter n₀, ?_⟩
    · rintro _ ⟨z, rfl⟩; dsimp only; rw [pksUncenteredVariance_two_eq hn₀_int hM h2_int z]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact (pksBetaVariance_eq_uncenteredVariance n₀ 2).symm
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨z, rfl⟩; dsimp only
    rw [pksUncenteredVariance_two_eq hn₀_int hM h2_int z]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Infimum equivalence bounds for all `1 ≤ β`:**
`(1 / 4) * V_β(n₀) ≤ inf_z Ṽ_z(β) ≤ V_β(n₀)`. -/
theorem pksBetaVariance_inf_bounds_of_one_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) {β : ℝ}
    (hβ : 1 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    (1 / 4 : ℝ) * pksBetaVariance n₀ β ≤ sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) ∧
      sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) ≤ pksBetaVariance n₀ β := by
  set M := ∫ x, n₀ x; set B₀ := pksVirialBarycenter n₀
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hB_int := integrable_norm_sub_rpow_mul hn₀_int hβ hβ_int B₀
  have hsmul_int := integrable_smul_of_rpow hn₀_int hβ hβ_int
  have h_lower : (1 / 4 : ℝ) * pksBetaVariance n₀ β ≤
      sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) := by
    refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨z, rfl⟩; dsimp only
    have hz_int := integrable_norm_sub_rpow_mul hn₀_int hβ hβ_int z
    have hB_sub : z - B₀ = M⁻¹ • ∫ x, n₀ x • (z - x) := by
      have hsub_eq : (fun x ↦ n₀ x • (z - x)) = fun x ↦ n₀ x • z - n₀ x • x :=
        funext fun x ↦ smul_sub (n₀ x) z x
      rw [hsub_eq, integral_sub (hn₀_int.smul_const z) hsmul_int, integral_smul_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
      dsimp only [B₀]; rw [pksVirialBarycenter_def]
    have hnorm_zB : ‖z - B₀‖ ≤ M⁻¹ * ∫ x, ‖x - z‖ * n₀ x := by
      rw [hB_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (hn₀_nn.mono fun x hx ↦ ?_))) (inv_nonneg.mpr hM.le)
      dsimp only at hx ⊢; rw [norm_smul, Real.norm_of_nonneg hx, norm_sub_rev, mul_comm]
    have hj_z := integral_rpow_norm_sub_rpow_le hn₀_int hn₀_nn hM z zero_lt_one hβ hz_int
    simp only [Real.rpow_one, div_one] at hj_z
    have hzB_le : ‖z - B₀‖ ^ β ≤ M⁻¹ * ∫ x, ‖x - z‖ ^ β * n₀ x :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_zB hβ_pos.le).trans hj_z
    set J := ∫ x, ‖x - B₀‖ ^ β * n₀ x; set I := ∫ x, ‖x - z‖ ^ β * n₀ x
    have hpt_bound : J ≤ 2 ^ (β - 1) * (I + ‖z - B₀‖ ^ β * M) := by
      dsimp only [J, I]
      rw [← integral_const_mul, ← integral_add hz_int (hn₀_int.const_mul _), ← integral_const_mul]
      refine integral_mono_ae hB_int ((hz_int.add (hn₀_int.const_mul _)).const_mul _)
        (hn₀_nn.mono fun x hx ↦ ?_)
      have h1 : ‖x - B₀‖ ≤ ‖x - z‖ + ‖z - B₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub x z B₀
      have h2 := (Real.rpow_le_rpow (norm_nonneg _) h1 hβ_pos.le).trans
        (add_rpow_le_two_rpow_sub_one_mul (norm_nonneg _) (norm_nonneg _) hβ)
      calc ‖x - B₀‖ ^ β * n₀ x ≤ (2 ^ (β - 1) * (‖x - z‖ ^ β + ‖z - B₀‖ ^ β)) * n₀ x :=
            mul_le_mul_of_nonneg_right h2 hx
        _ = 2 ^ (β - 1) * (‖x - z‖ ^ β * n₀ x + ‖z - B₀‖ ^ β * n₀ x) := by ring
    have hM_bound : M⁻¹ * J ≤ 2 ^ β * (M⁻¹ * I) := by
      have hMne : M ≠ 0 := hM.ne'
      calc M⁻¹ * J ≤ M⁻¹ * (2 ^ (β - 1) * (I + ‖z - B₀‖ ^ β * M)) :=
            mul_le_mul_of_nonneg_left hpt_bound (inv_nonneg.mpr hM.le)
        _ = 2 ^ (β - 1) * (M⁻¹ * I + ‖z - B₀‖ ^ β) := by field_simp
        _ ≤ 2 ^ (β - 1) * (M⁻¹ * I + M⁻¹ * I) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hzB_le _) (Real.rpow_nonneg zero_le_two _)
        _ = 2 ^ β * (M⁻¹ * I) := by
            rw [← two_mul, ← mul_assoc, show (2 : ℝ) ^ (β - 1) * 2 = 2 ^ β by
              rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_mul_cancel₀ _ two_ne_zero]]
    have h_nn (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ M⁻¹ * ∫ x, ‖x - w‖ ^ β * n₀ x :=
      mul_nonneg (inv_nonneg.mpr hM.le) (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx))
    have hV_le := Real.rpow_le_rpow (h_nn B₀) hM_bound (div_nonneg zero_le_two hβ_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (h_nn z), ← Real.rpow_mul zero_le_two,
      mul_div_cancel₀ _ hβ_pos.ne', Real.rpow_two] at hV_le
    rw [pksBetaVariance_def, pksUncenteredVariance_def]
    change (1 / 4 : ℝ) * (M⁻¹ * J) ^ (2 / β) ≤ (M⁻¹ * I) ^ (2 / β); linarith
  refine ⟨h_lower, ?_⟩
  rw [pksBetaVariance_eq_uncenteredVariance]
  exact csInf_le (bddBelow_range_pksUncenteredVariance hn₀_nn β) ⟨B₀, rfl⟩

/-- **Infimum equivalence bounds for `2 ≤ β`:**
`(1 / 4) * V_β(n₀) ≤ inf_z Ṽ_z(β) ≤ V_β(n₀)`. -/
theorem pksBetaVariance_inf_bounds {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x) {β : ℝ}
    (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    (1 / 4 : ℝ) * pksBetaVariance n₀ β ≤ sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) ∧
      sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) ≤ pksBetaVariance n₀ β :=
  pksBetaVariance_inf_bounds_of_one_le hn₀_int hn₀_nn hM (by linarith) hβ_int

end VarianceProperties

end Papers.arxiv_2306_07076

end
