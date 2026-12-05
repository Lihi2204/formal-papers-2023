module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import Papers.arxiv_2307_15023.Defs
public import Papers.arxiv_2307_15023.ExtremeDesigns
public import Papers.arxiv_2307_15023.ParetoEquation
public import Papers.arxiv_2307_15023.ParetoDesign

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Subspace Beamforming Tradeoff, Pareto Boundary, and Measurability

Formalizes Corollary 1, Remark 9, the instantaneous pointwise sandwich inequalities, and
measurability and integrability of the Pareto-optimal instantaneous rates from Ouyang, Liu, and
Zhang, *Revealing the Impact of Beamforming in ISAC* (`arXiv:2307.15023v1`), under standard Lean
axioms.

## Main declarations

- `subspaceBeamformer_norm_eq_one`, `subspaceBeamformer_zero`, `subspaceBeamformer_one`,
  `commRate_subspaceBeamformer_zero`, `sensingRate_subspaceBeamformer_zero`,
  `commRate_subspaceBeamformer_one`, `sensingRate_subspaceBeamformer_one`: unit-norm and endpoint
  properties of the subspace beamformer `w_ξ`.
- `monotoneOn_commRate_subspaceBeamformer`, `antitoneOn_sensingRate_subspaceBeamformer`:
  monotonicity of communication and sensing rates along `ξ ∈ [0, 1]`.
- `subspaceBeamformer_eq_normalize_nonneg_comb`, `exists_xi_paretoBeamformer_rates_eq`,
  `paretoBeamformer_mem_span`: nonnegative linear combination and subspace span characterizations.
- `instParetoRateRegion`, `instSubspaceRateRegion`, `IsParetoOptimal`,
  `instSubspaceRateRegion_eq_instParetoRateRegion`, `instParetoRateRegion_eq_instISACRateRegion`,
  `instSubspaceRateRegion_eq_instISACRateRegion`,
  `exists_xi_of_isParetoOptimal_instISACRateRegion`: equivalence of instantaneous rate regions and
  Pareto boundary achievability by `w_ξ`.
- `scInstCommRate_le_paretoInstCommRate`, `paretoInstCommRate_le_ccInstCommRate`,
  `ccInstSensingRate_le_paretoInstSensingRate`, `paretoInstSensingRate_le_scSensingRate`,
  `paretoInstCommRate_zero`, `paretoInstSensingRate_zero`, `paretoInstCommRate_one`,
  `paretoInstSensingRate_one`: pointwise sandwich inequalities and endpoints.
- `measurable_paretoOptRate`, `measurable_paretoInstCommRate`, `measurable_paretoInstSensingRate`,
  `integrable_paretoInstCommRate`, `integrable_paretoInstSensingRate`: measurability and
  integrability under `rayleighChannelMeasure`.

## Source correspondence

- `Manuscript.tex`, Section III-C (Corollary 1, Remark 9, Fig. 2,
  and the sandwich bounds before Corollary 2) and Appendix E.
-/

namespace Papers.arxiv_2307_15023

open Filter MeasureTheory Real Topology
open scoped InnerProductSpace

public section

/-! ### Helper Algebra for Subspace Vectors -/

private lemma inner_real_smul_left {M : ℕ} (r : ℝ) (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (r • x) y = (r : ℂ) * inner ℂ x y := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

private lemma inner_real_smul_right {M : ℕ} (r : ℝ) (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ x (r • y) = (r : ℂ) * inner ℂ x y := by
  rw [← Complex.coe_smul, inner_smul_right]

private lemma commRate_nonneg {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hc w : EuclideanSpace ℂ (Fin M)) :
    0 ≤ commRate p hc w := by
  rw [commRate_def]
  exact Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg ‖inner ℂ w hc‖])

private lemma sensingRate_nonneg {M : ℕ} (N L : ℕ) {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    (hs w : EuclideanSpace ℂ (Fin M)) :
    0 ≤ sensingRate N L p αs hs w := by
  rw [sensingRate_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) ?_
  have hterm : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2 := by positivity
  exact Real.logb_nonneg one_lt_two (by linarith)

private lemma inner_hc_phaseAlign_hs {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ hc (phaseAlign N L p αs hc hs • hs) = (‖inner ℂ hc hs‖ : ℂ) := by
  have hNL : 0 < (N : ℝ) * (L : ℝ) * αs := by positivity
  have hc_pos : 0 < p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) := mul_pos hp (Real.sqrt_pos.mpr hNL)
  have hu2 := inner_paretoH1_u2 (N := N) (L := L) (αs := αs) hp hc hs
  have hmul : Real.sqrt p * Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) =
      p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) := by
    have h1 : p * (N : ℝ) * (L : ℝ) * αs = p * ((N : ℝ) * (L : ℝ) * αs) := by ring
    rw [h1, Real.sqrt_mul hp.le, ← mul_assoc, Real.mul_self_sqrt hp.le]
  rw [paretoH1_def, paretoH2_def, smul_comm, inner_real_smul_left, inner_real_smul_right,
    ← mul_assoc, ← Complex.ofReal_mul, hmul, paretoAlpha12_def, norm_mul, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hu2
  rw [Complex.ofReal_mul (p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs))] at hu2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne') hu2

private lemma subspaceVec_norm_sq {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs ξ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    ‖(ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • hs)‖ ^ 2 =
      ξ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ + (1 - ξ) ^ 2 * ‖hs‖ ^ 2 := by
  set u := phaseAlign N L p αs hc hs • hs
  set v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • u
  have hcu : inner ℂ hc u = (‖inner ℂ hc hs‖ : ℂ) := inner_hc_phaseAlign_hs hN hL hp hαs hc hs
  have huc : inner ℂ u hc = (‖inner ℂ hc hs‖ : ℂ) := by
    rw [← inner_conj_symm, hcu, Complex.conj_ofReal]
  have huu : inner ℂ u u = ((‖hs‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', norm_phaseAlign,
      Complex.ofReal_one, one_pow, one_mul, inner_self_eq_norm_sq_to_K]
    simp
  have hcc : inner ℂ hc hc = ((‖hc‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hvv : inner ℂ v v =
      ((ξ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ +
        (1 - ξ) ^ 2 * ‖hs‖ ^ 2 : ℝ) : ℂ) := by
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hcc, hcu, huc, huu]
    push_cast; ring
  rw [inner_self_eq_norm_sq_to_K] at hvv
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hvv)

private lemma subspaceDenom_pos {M : ℕ} {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    0 < ξ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ + (1 - ξ) ^ 2 * ‖hs‖ ^ 2 := by
  have ha : 0 < ‖hc‖ := norm_pos_iff.mpr hc0
  have hb : 0 < ‖hs‖ := norm_pos_iff.mpr hs0
  have h1 : 0 ≤ 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ := by
    have := hξ.1; have := hξ.2; positivity
  rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
  · nlinarith [sq_pos_of_pos hb]
  · have h2 : 0 < ξ ^ 2 * ‖hc‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 - ξ) ^ 2 * ‖hs‖ ^ 2 := by positivity
    linarith

/-! ### Section III-C: Subspace Beamformer Properties (Eq. (14), Fig. 2) -/

/-- The subspace beamformer `w_ξ` has unit norm for every `ξ ∈ [0, 1]` and nonzero channels
`h_c, h_s`. -/
theorem subspaceBeamformer_norm_eq_one {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs ξ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    ‖subspaceBeamformer N L p αs ξ hc hs‖ = 1 := by
  rw [subspaceBeamformer_def]
  set v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • hs)
  have hsq : 0 < ‖v‖ ^ 2 := by
    rw [subspaceVec_norm_sq hN hL hp hαs hc hs]
    exact subspaceDenom_pos hξ hc0 hs0
  have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

/-- At `ξ = 1`, the subspace beamformer reduces to the C-C beamformer `w_c`. -/
theorem subspaceBeamformer_one {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    subspaceBeamformer N L p αs 1 hc hs = ccBeamformer hc := by
  rw [subspaceBeamformer_def, ccBeamformer_def]
  simp

/-- At `ξ = 0`, the subspace beamformer equals the phase-aligned S-C beamformer
`e^{-j ∠α_{12}} w_s`. -/
theorem subspaceBeamformer_zero {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    subspaceBeamformer N L p αs 0 hc hs =
      phaseAlign N L p αs hc hs • scBeamformer hs := by
  rw [subspaceBeamformer_def, scBeamformer_def]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, Complex.ofReal_one, one_smul, zero_add,
    norm_smul, norm_phaseAlign, one_mul]
  exact smul_comm (‖hs‖⁻¹ : ℝ) (phaseAlign N L p αs hc hs) hs

/-- At `ξ = 0`, the subspace beamformer achieves the S-C instantaneous communication rate. -/
theorem commRate_subspaceBeamformer_zero {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    commRate p hc (subspaceBeamformer N L p αs 0 hc hs) = scInstCommRate p hs hc := by
  rw [subspaceBeamformer_zero, commRate_def, scInstCommRate_def, commRate_def,
    inner_smul_left, norm_mul, Complex.norm_conj, norm_phaseAlign, one_mul]

/-- At `ξ = 0`, the subspace beamformer achieves the S-C sensing rate. -/
theorem sensingRate_subspaceBeamformer_zero {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    sensingRate N L p αs hs (subspaceBeamformer N L p αs 0 hc hs) =
      scSensingRate N L p αs hs := by
  rw [subspaceBeamformer_zero, sensingRate_def, scSensingRate_def, sensingRate_def,
    inner_smul_left, norm_mul, Complex.norm_conj, norm_phaseAlign, one_mul]

/-- At `ξ = 1`, the subspace beamformer achieves the C-C instantaneous communication rate. -/
theorem commRate_subspaceBeamformer_one {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    commRate p hc (subspaceBeamformer N L p αs 1 hc hs) = ccInstCommRate p hc := by
  rw [subspaceBeamformer_one]
  by_cases hc0 : hc = 0
  · subst hc0; rw [commRate_def, ccInstCommRate_def]; simp
  · exact pareto_commRate_ccBeamformer hc0

/-- At `ξ = 1`, the subspace beamformer achieves the C-C instantaneous sensing rate. -/
theorem sensingRate_subspaceBeamformer_one {M N L : ℕ} (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    sensingRate N L p αs hs (subspaceBeamformer N L p αs 1 hc hs) =
      ccInstSensingRate N L p αs hs hc := by
  rw [subspaceBeamformer_one, ccInstSensingRate_def]

/-! ### Monotonicity in `ξ ∈ [0, 1]` (Appendix E) -/

private lemma norm_inner_subspaceBeamformer_hc_sq {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs ξ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    let D := ξ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ + (1 - ξ) ^ 2 * ‖hs‖ ^ 2
    ‖inner ℂ (subspaceBeamformer N L p αs ξ hc hs) hc‖ ^ 2 =
      ‖hc‖ ^ 2 - (‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2) * ((1 - ξ) ^ 2 / D) := by
  intro D
  have hD : 0 < D := subspaceDenom_pos hξ hc0 hs0
  set u := phaseAlign N L p αs hc hs • hs
  set v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • u
  have hv_sq : ‖v‖ ^ 2 = D := subspaceVec_norm_sq hN hL hp hαs hc hs
  have hcu : inner ℂ hc u = (‖inner ℂ hc hs‖ : ℂ) := inner_hc_phaseAlign_hs hN hL hp hαs hc hs
  have hcc : inner ℂ hc hc = ((‖hc‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hcv : inner ℂ hc v = ((ξ * ‖hc‖ ^ 2 + (1 - ξ) * ‖inner ℂ hc hs‖ : ℝ) : ℂ) := by
    simp only [v, inner_add_right, inner_smul_right, hcc, hcu]
    push_cast; ring
  have hnorm_eq : ‖inner ℂ (subspaceBeamformer N L p αs ξ hc hs) hc‖ ^ 2 =
      (ξ * ‖hc‖ ^ 2 + (1 - ξ) * ‖inner ℂ hc hs‖) ^ 2 / D := by
    rw [norm_inner_symm, subspaceBeamformer_def]
    change ‖inner ℂ hc ((‖v‖⁻¹ : ℝ) • v)‖ ^ 2 = _
    rw [inner_real_smul_right, hcv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, inv_pow, hv_sq, div_eq_inv_mul]
  rw [hnorm_eq]
  have hid : (ξ * ‖hc‖ ^ 2 + (1 - ξ) * ‖inner ℂ hc hs‖) ^ 2 =
      ‖hc‖ ^ 2 * D - (‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2) * (1 - ξ) ^ 2 := by
    dsimp only [D]; ring
  rw [hid, sub_div, mul_div_cancel_right₀ _ hD.ne', mul_div_assoc]

private lemma norm_inner_subspaceBeamformer_hs_sq {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs ξ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    let D := ξ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ * (1 - ξ) * ‖inner ℂ hc hs‖ + (1 - ξ) ^ 2 * ‖hs‖ ^ 2
    ‖inner ℂ (subspaceBeamformer N L p αs ξ hc hs) hs‖ ^ 2 =
      ‖hs‖ ^ 2 - (‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2) * (ξ ^ 2 / D) := by
  intro D
  have hD : 0 < D := subspaceDenom_pos hξ hc0 hs0
  set u := phaseAlign N L p αs hc hs • hs
  set v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • u
  have hv_sq : ‖v‖ ^ 2 = D := subspaceVec_norm_sq hN hL hp hαs hc hs
  have hcu : inner ℂ hc u = (‖inner ℂ hc hs‖ : ℂ) := inner_hc_phaseAlign_hs hN hL hp hαs hc hs
  have huc : inner ℂ u hc = (‖inner ℂ hc hs‖ : ℂ) := by
    rw [← inner_conj_symm, hcu, Complex.conj_ofReal]
  have huu : inner ℂ u u = ((‖hs‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', norm_phaseAlign,
      Complex.ofReal_one, one_pow, one_mul, inner_self_eq_norm_sq_to_K]
    simp
  have huv : inner ℂ u v = ((ξ * ‖inner ℂ hc hs‖ + (1 - ξ) * ‖hs‖ ^ 2 : ℝ) : ℂ) := by
    simp only [v, inner_add_right, inner_smul_right, huc, huu]
    push_cast; ring
  have hnorm_u : ‖inner ℂ (subspaceBeamformer N L p αs ξ hc hs) hs‖ =
      ‖inner ℂ u (subspaceBeamformer N L p αs ξ hc hs)‖ := by
    rw [norm_inner_symm]
    simp only [u, inner_smul_left, norm_mul, Complex.norm_conj, norm_phaseAlign, one_mul]
  have hnorm_eq : ‖inner ℂ (subspaceBeamformer N L p αs ξ hc hs) hs‖ ^ 2 =
      (ξ * ‖inner ℂ hc hs‖ + (1 - ξ) * ‖hs‖ ^ 2) ^ 2 / D := by
    rw [hnorm_u, subspaceBeamformer_def]
    change ‖inner ℂ u ((‖v‖⁻¹ : ℝ) • v)‖ ^ 2 = _
    rw [inner_real_smul_right, huv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, inv_pow, hv_sq, div_eq_inv_mul]
  rw [hnorm_eq]
  have hid : (ξ * ‖inner ℂ hc hs‖ + (1 - ξ) * ‖hs‖ ^ 2) ^ 2 =
      ‖hs‖ ^ 2 * D - (‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2) * ξ ^ 2 := by
    dsimp only [D]; ring
  rw [hid, sub_div, mul_div_cancel_right₀ _ hD.ne', mul_div_assoc]

/-- The communication rate `R_c(w_ξ)` is monotonically nondecreasing in `ξ ∈ [0, 1]`. -/
theorem monotoneOn_commRate_subspaceBeamformer {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    MonotoneOn (fun ξ ↦ commRate p hc (subspaceBeamformer N L p αs ξ hc hs))
      (Set.Icc (0 : ℝ) 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  dsimp only
  rw [commRate_def, commRate_def]
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hp.le) 1
  rw [norm_inner_subspaceBeamformer_hc_sq hN hL hp hαs hξ₁ hc0 hs0,
    norm_inner_subspaceBeamformer_hc_sq hN hL hp hαs hξ₂ hc0 hs0]
  set D₁ := ξ₁ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ₁ * (1 - ξ₁) * ‖inner ℂ hc hs‖ + (1 - ξ₁) ^ 2 * ‖hs‖ ^ 2
  set D₂ := ξ₂ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ₂ * (1 - ξ₂) * ‖inner ℂ hc hs‖ + (1 - ξ₂) ^ 2 * ‖hs‖ ^ 2
  have hD₁ : 0 < D₁ := subspaceDenom_pos hξ₁ hc0 hs0
  have hD₂ : 0 < D₂ := subspaceDenom_pos hξ₂ hc0 hs0
  have hcs : 0 ≤ ‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) hc hs
    nlinarith [norm_nonneg (inner ℂ hc hs), norm_nonneg hc, norm_nonneg hs]
  have hfrac : (1 - ξ₂) ^ 2 / D₂ ≤ (1 - ξ₁) ^ 2 / D₁ := by
    rw [div_le_div_iff₀ hD₂ hD₁]
    have hdiff : (1 - ξ₁) ^ 2 * D₂ - (1 - ξ₂) ^ 2 * D₁ =
        (ξ₂ - ξ₁) * (‖hc‖ ^ 2 * (ξ₂ * (1 - ξ₁) + ξ₁ * (1 - ξ₂)) +
          2 * ‖inner ℂ hc hs‖ * (1 - ξ₁) * (1 - ξ₂)) := by
      dsimp only [D₁, D₂]; ring
    have h1 : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr hle
    have h2 : 0 ≤ 1 - ξ₁ := sub_nonneg.mpr hξ₁.2
    have h3 : 0 ≤ 1 - ξ₂ := sub_nonneg.mpr hξ₂.2
    have h4 : 0 ≤ ξ₁ := hξ₁.1
    have h5 : 0 ≤ ξ₂ := hξ₂.1
    have hpos : 0 ≤ (1 - ξ₁) ^ 2 * D₂ - (1 - ξ₂) ^ 2 * D₁ := by
      rw [hdiff]; positivity
    linarith
  nlinarith

/-- The sensing rate `R_s(w_ξ)` is monotonically nonincreasing in `ξ ∈ [0, 1]`. -/
theorem antitoneOn_sensingRate_subspaceBeamformer {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    AntitoneOn (fun ξ ↦ sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs))
      (Set.Icc (0 : ℝ) 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  dsimp only
  rw [sensingRate_def, sensingRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hc_nn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hc_nn) 1
  rw [norm_inner_subspaceBeamformer_hs_sq hN hL hp hαs hξ₁ hc0 hs0,
    norm_inner_subspaceBeamformer_hs_sq hN hL hp hαs hξ₂ hc0 hs0]
  set D₁ := ξ₁ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ₁ * (1 - ξ₁) * ‖inner ℂ hc hs‖ + (1 - ξ₁) ^ 2 * ‖hs‖ ^ 2
  set D₂ := ξ₂ ^ 2 * ‖hc‖ ^ 2 + 2 * ξ₂ * (1 - ξ₂) * ‖inner ℂ hc hs‖ + (1 - ξ₂) ^ 2 * ‖hs‖ ^ 2
  have hD₁ : 0 < D₁ := subspaceDenom_pos hξ₁ hc0 hs0
  have hD₂ : 0 < D₂ := subspaceDenom_pos hξ₂ hc0 hs0
  have hcs : 0 ≤ ‖hc‖ ^ 2 * ‖hs‖ ^ 2 - ‖inner ℂ hc hs‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) hc hs
    nlinarith [norm_nonneg (inner ℂ hc hs), norm_nonneg hc, norm_nonneg hs]
  have hfrac : ξ₁ ^ 2 / D₁ ≤ ξ₂ ^ 2 / D₂ := by
    rw [div_le_div_iff₀ hD₁ hD₂]
    have hdiff : ξ₂ ^ 2 * D₁ - ξ₁ ^ 2 * D₂ =
        (ξ₂ - ξ₁) * (‖hs‖ ^ 2 * (ξ₂ * (1 - ξ₁) + ξ₁ * (1 - ξ₂)) +
          2 * ‖inner ℂ hc hs‖ * ξ₁ * ξ₂) := by
      dsimp only [D₁, D₂]; ring
    have h1 : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr hle
    have h2 : 0 ≤ 1 - ξ₁ := sub_nonneg.mpr hξ₁.2
    have h3 : 0 ≤ 1 - ξ₂ := sub_nonneg.mpr hξ₂.2
    have h4 : 0 ≤ ξ₁ := hξ₁.1
    have h5 : 0 ≤ ξ₂ := hξ₂.1
    have hpos : 0 ≤ ξ₂ ^ 2 * D₁ - ξ₁ ^ 2 * D₂ := by
      rw [hdiff]; positivity
    linarith
  nlinarith

/-! ### Remark 9: Nonnegative Combinations and Subspace Characterization -/

/-- Normalizing any nonzero nonnegative real linear combination of `h_c` and
`h_s e^{-j ∠α_{12}}` yields the subspace beamformer `w_ξ` with `ξ = c₁ / (c₁ + c₂)`. -/
theorem subspaceBeamformer_eq_normalize_nonneg_comb {M N L : ℕ} (p αs : ℝ)
    {c₁ c₂ : ℝ} (hs_pos : 0 < c₁ + c₂) (hc hs : EuclideanSpace ℂ (Fin M)) :
    let u := (c₁ : ℂ) • hc + (c₂ : ℂ) • (phaseAlign N L p αs hc hs • hs)
    (‖u‖⁻¹ : ℝ) • u = subspaceBeamformer N L p αs (c₁ / (c₁ + c₂)) hc hs := by
  intro u
  rw [subspaceBeamformer_def]
  have hsub : 1 - c₁ / (c₁ + c₂) = c₂ / (c₁ + c₂) := by
    field_simp [hs_pos.ne']; ring
  have hv : ((c₁ / (c₁ + c₂) : ℝ) : ℂ) • hc +
      ((1 - c₁ / (c₁ + c₂) : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • hs) =
      ((c₁ + c₂)⁻¹ : ℝ) • u := by
    dsimp only [u]
    rw [hsub, ← Complex.coe_smul, smul_add, smul_smul, smul_smul, smul_smul,
      div_eq_inv_mul, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      smul_smul]
  dsimp only
  rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_inv_rev, inv_inv,
    smul_smul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]

/-- Every rate pair achieved by `paretoBeamformer` for `α ∈ [0, 1]` is identically achieved by
`subspaceBeamformer` for some `ξ ∈ [0, 1]`. -/
theorem exists_xi_paretoBeamformer_rates_eq {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      sensingRate N L p αs hs (paretoBeamformer N L p αs α hc hs) =
          sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs) ∧
        commRate p hc (paretoBeamformer N L p αs α hc hs) =
          commRate p hc (subspaceBeamformer N L p αs ξ hc hs) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inl rfl), subspaceBeamformer_one]
    exact ⟨rfl, rfl⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inl rfl),
      sensingRate_subspaceBeamformer_zero, commRate_subspaceBeamformer_zero,
      scSensingRate_def, scInstCommRate_def]
    exact ⟨rfl, rfl⟩
  by_cases hcc : α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
      ccInstSensingRate N L p αs hs hc
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inr ⟨hα1, hcc⟩), subspaceBeamformer_one]
    exact ⟨rfl, rfl⟩
  push Not at hcc
  by_cases hsc : (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inr ⟨hα0, hcc, hsc⟩),
      sensingRate_subspaceBeamformer_zero, commRate_subspaceBeamformer_zero,
      scSensingRate_def, scInstCommRate_def]
    exact ⟨rfl, rfl⟩
  push Not at hsc
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  have hμ := paretoMu_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  set Rstar := paretoOptRate N L p αs α hc hs
  set μ1 := paretoMu1 N L p αs α Rstar hc hs
  set μ2 := paretoMu2 N L p αs α Rstar hc hs
  set y1 := Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1)
  set y2 := Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1)
  have hy1 : 0 < y1 := Real.sqrt_pos.mpr (by
    linarith [Real.one_lt_exp_iff.mpr (mul_pos (paretoBeta1_pos hα1) hu.1)])
  have hy2 : 0 < y2 := Real.sqrt_pos.mpr (by
    linarith [Real.one_lt_exp_iff.mpr (mul_pos (paretoBeta2_pos hL hα0) hu.1)])
  set c₁ := μ1 * y1 * Real.sqrt p
  set c₂ := μ2 * y2 * Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs)
  have hc₁ : 0 < c₁ := mul_pos (mul_pos hμ.1 hy1) (Real.sqrt_pos.mpr hp)
  have hc₂ : 0 < c₂ := mul_pos (mul_pos hμ.2 hy2) (Real.sqrt_pos.mpr (by positivity))
  have hsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  refine ⟨c₁ / (c₁ + c₂), ⟨div_nonneg hc₁.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩, ?_⟩
  have hbw : paretoBeamformer N L p αs α hc hs =
      subspaceBeamformer N L p αs (c₁ / (c₁ + c₂)) hc hs := by
    rw [← subspaceBeamformer_eq_normalize_nonneg_comb p αs hsum hc hs, paretoBeamformer_def]
    simp only [not_le.mpr hα0, not_le.mpr hα1, not_le.mpr hcc, not_le.mpr hsc, ↓reduceIte]
    have hv_eq :
        ((μ1 * y1 : ℝ) : ℂ) • paretoH1 p hc +
          ((μ2 * y2 : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs) =
          (c₁ : ℂ) • hc + (c₂ : ℂ) • (phaseAlign N L p αs hc hs • hs) := by
      rw [paretoH1_def, paretoH2_def, smul_comm (phaseAlign N L p αs hc hs),
        ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    simp_rw [← Complex.ofReal_mul]
    rw [show ((paretoMu1 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs *
          Real.sqrt (Real.exp (paretoBeta1 α * paretoOptRate N L p αs α hc hs) - 1) : ℝ) : ℂ) •
            paretoH1 p hc +
          ((paretoMu2 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs *
            Real.sqrt (Real.exp (paretoBeta2 L α * paretoOptRate N L p αs α hc hs) - 1) : ℝ) : ℂ) •
            (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs) =
          (c₁ : ℂ) • hc + (c₂ : ℂ) • (phaseAlign N L p αs hc hs • hs) from hv_eq]
  rw [hbw]
  exact ⟨rfl, rfl⟩

/-- Remark 9: For every rate-profile parameter `α`, the Pareto-optimal beamformer lies in the
complex subspace spanned by `h_c` and `h_s e^{-j ∠α_{12}}`. -/
theorem paretoBeamformer_mem_span {M N L : ℕ} (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoBeamformer N L p αs α hc hs ∈
      Submodule.span ℂ ({hc, phaseAlign N L p αs hc hs • hs} : Set (EuclideanSpace ℂ (Fin M))) := by
  set u := phaseAlign N L p αs hc hs • hs
  set S := Submodule.span ℂ ({hc, u} : Set (EuclideanSpace ℂ (Fin M)))
  have hhc : hc ∈ S := Submodule.subset_span (Set.mem_insert hc _)
  have hu : u ∈ S := Submodule.subset_span (Set.mem_insert_of_mem hc (Set.mem_singleton u))
  have hhs : hs ∈ S := by
    have hphase : star (phaseAlign N L p αs hc hs) * phaseAlign N L p αs hc hs = 1 := by
      rw [Complex.star_def, Complex.conj_mul', norm_phaseAlign]; simp
    have hsmul : star (phaseAlign N L p αs hc hs) • u = hs := by
      rw [smul_smul, hphase, one_smul]
    rw [← hsmul]
    exact S.smul_mem _ hu
  have hcc_mem : ccBeamformer hc ∈ S := by
    rw [ccBeamformer_def, ← Complex.coe_smul]
    exact S.smul_mem _ hhc
  have hsc_mem : scBeamformer hs ∈ S := by
    rw [scBeamformer_def, ← Complex.coe_smul]
    exact S.smul_mem _ hhs
  rw [paretoBeamformer_def]
  dsimp only
  split_ifs
  · exact hcc_mem
  · exact hsc_mem
  · exact hcc_mem
  · exact hsc_mem
  · rw [← Complex.coe_smul]
    refine S.smul_mem _ (S.add_mem ?_ ?_)
    · rw [paretoH1_def, ← Complex.coe_smul]
      exact S.smul_mem _ (S.smul_mem _ hhc)
    · rw [paretoH2_def, ← Complex.coe_smul]
      exact S.smul_mem _ (S.smul_mem _ (S.smul_mem _ hhs))

/-! ### Corollary 1: Instantaneous Rate Regions and Pareto Boundary (Appendix E) -/

/-- Instantaneous rate region `C_1` attained by `paretoBeamformer` over `α ∈ [0, 1]`
(Appendix E, Eq. (27)). -/
def instParetoRateRegion {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    q.1 ∈ Set.Icc 0 (paretoInstSensingRate N L p αs α hs hc) ∧
    q.2 ∈ Set.Icc 0 (paretoInstCommRate N L p αs α hs hc)}

lemma mem_instParetoRateRegion_iff {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ instParetoRateRegion N L p αs hc hs ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        q.1 ∈ Set.Icc 0 (paretoInstSensingRate N L p αs α hs hc) ∧
        q.2 ∈ Set.Icc 0 (paretoInstCommRate N L p αs α hs hc) := by
  rfl

/-- Instantaneous rate region `C_2` attained by `subspaceBeamformer` over `ξ ∈ [0, 1]`
(Appendix E, Eq. (28)). -/
def instSubspaceRateRegion {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
    q.1 ∈ Set.Icc 0 (sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs)) ∧
    q.2 ∈ Set.Icc 0 (commRate p hc (subspaceBeamformer N L p αs ξ hc hs))}

lemma mem_instSubspaceRateRegion_iff {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ instSubspaceRateRegion N L p αs hc hs ↔
      ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        q.1 ∈ Set.Icc 0 (sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs)) ∧
        q.2 ∈ Set.Icc 0 (commRate p hc (subspaceBeamformer N L p αs ξ hc hs)) := by
  rfl

/-- A point `q` is Pareto-optimal in a 2D rate region `C` if `q ∈ C` and no other point `q' ∈ C`
dominates `q` componentwise. -/
def IsParetoOptimal (C : Set (ℝ × ℝ)) (q : ℝ × ℝ) : Prop :=
  q ∈ C ∧ ∀ q' ∈ C, q.1 ≤ q'.1 → q.2 ≤ q'.2 → q' = q

lemma isParetoOptimal_iff (C : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    IsParetoOptimal C q ↔ q ∈ C ∧ ∀ q' ∈ C, q.1 ≤ q'.1 → q.2 ≤ q'.2 → q' = q := by
  rfl

private lemma instParetoRateRegion_subset_instSubspaceRateRegion {M N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instParetoRateRegion N L p αs hc hs ⊆ instSubspaceRateRegion N L p αs hc hs := by
  intro q hq
  rw [mem_instParetoRateRegion_iff] at hq
  rcases hq with ⟨α, hα, hq1, hq2⟩
  obtain ⟨ξ, hξ, hs_eq, hc_eq⟩ := exists_xi_paretoBeamformer_rates_eq hN hL hp hαs hα hc0 hs0
  rw [mem_instSubspaceRateRegion_iff]
  refine ⟨ξ, hξ, ?_, ?_⟩
  · simpa only [paretoInstSensingRate_def, hs_eq] using hq1
  · simpa only [paretoInstCommRate_def, hc_eq] using hq2

private lemma instSubspaceRateRegion_subset_instISACRateRegion {M N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instSubspaceRateRegion N L p αs hc hs ⊆ instISACRateRegion N L p αs hc hs := by
  intro q hq
  rw [mem_instSubspaceRateRegion_iff] at hq
  rcases hq with ⟨ξ, hξ, hq1, hq2⟩
  rw [mem_instISACRateRegion_iff]
  exact ⟨subspaceBeamformer N L p αs ξ hc hs,
    subspaceBeamformer_norm_eq_one hN hL hp hαs hξ hc0 hs0, hq1, hq2⟩

private lemma instISACRateRegion_subset_instParetoRateRegion {M N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instISACRateRegion N L p αs hc hs ⊆ instParetoRateRegion N L p αs hc hs := by
  intro q hq
  rw [mem_instISACRateRegion_iff] at hq
  rcases hq with ⟨w, hw, hq1, hq2⟩
  rw [mem_instParetoRateRegion_iff]
  by_cases hsum0 : q.1 + q.2 = 0
  · have h1 : q.1 = 0 := by linarith [hq1.1, hq2.1]
    have h2 : q.2 = 0 := by linarith [hq1.1, hq2.1]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · rw [h1, paretoInstSensingRate_def]
      exact ⟨le_rfl, sensingRate_nonneg N L hp.le hαs.le hs _⟩
    · rw [h2, paretoInstCommRate_def]
      exact ⟨le_rfl, commRate_nonneg hp.le hc _⟩
  · have hsum_pos : 0 < q.1 + q.2 := lt_of_le_of_ne (add_nonneg hq1.1 hq2.1) (Ne.symm hsum0)
    set R := q.1 + q.2
    set α := q.1 / R
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hq1.1 hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith [hq2.1])⟩
    have hαR : α * R = q.1 := div_mul_cancel₀ q.1 hsum_pos.ne'
    have h1αR : (1 - α) * R = q.2 := by
      have : 1 - α = q.2 / R := by
        dsimp only [α, R]
        rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hsum_pos.ne']
      rw [this, div_mul_cancel₀ q.2 hsum_pos.ne']
    have hfeas : IsParetoFeasible N L p αs α hc hs w R :=
      (isParetoFeasible_iff ..).mpr ⟨hw, hαR.symm ▸ hq1.2, h1αR.symm ▸ hq2.2⟩
    have hRle : R ≤ paretoOptRate N L p αs α hc hs :=
      paretoOptRate_isGreatest hN hL hp hαs hα hc0 hs0 hfeas
    have hopt := (isParetoFeasible_iff ..).mp
      (isParetoFeasible_paretoBeamformer hN hL hp hαs hα hc0 hs0)
    refine ⟨α, hα, ⟨hq1.1, ?_⟩, ⟨hq2.1, ?_⟩⟩
    · rw [paretoInstSensingRate_def]
      exact (hαR ▸ mul_le_mul_of_nonneg_left hRle hα.1).trans hopt.2.1
    · rw [paretoInstCommRate_def]
      exact (h1αR ▸ mul_le_mul_of_nonneg_left hRle (sub_nonneg.mpr hα.2)).trans hopt.2.2

/-- Appendix E: The subspace rate region `C_2` coincides with the Pareto rate region `C_1`. -/
theorem instSubspaceRateRegion_eq_instParetoRateRegion {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instSubspaceRateRegion N L p αs hc hs = instParetoRateRegion N L p αs hc hs :=
  Set.Subset.antisymm
    ((instSubspaceRateRegion_subset_instISACRateRegion hN hL hp hαs hc0 hs0).trans
      (instISACRateRegion_subset_instParetoRateRegion hN hL hp hαs hc0 hs0))
    (instParetoRateRegion_subset_instSubspaceRateRegion hN hL hp hαs hc0 hs0)

/-- The Pareto rate region `C_1` coincides with the full instantaneous ISAC rate region. -/
theorem instParetoRateRegion_eq_instISACRateRegion {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instParetoRateRegion N L p αs hc hs = instISACRateRegion N L p αs hc hs :=
  Set.Subset.antisymm
    ((instParetoRateRegion_subset_instSubspaceRateRegion hN hL hp hαs hc0 hs0).trans
      (instSubspaceRateRegion_subset_instISACRateRegion hN hL hp hαs hc0 hs0))
    (instISACRateRegion_subset_instParetoRateRegion hN hL hp hαs hc0 hs0)

/-- Corollary 1: The subspace rate region `C_2` coincides with the full instantaneous ISAC rate
region. -/
theorem instSubspaceRateRegion_eq_instISACRateRegion {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    instSubspaceRateRegion N L p αs hc hs = instISACRateRegion N L p αs hc hs :=
  (instSubspaceRateRegion_eq_instParetoRateRegion hN hL hp hαs hc0 hs0).trans
    (instParetoRateRegion_eq_instISACRateRegion hN hL hp hαs hc0 hs0)

/-- Corollary 1 (Pareto boundary): Every Pareto-optimal rate pair of the instantaneous ISAC rate
region is achieved by `subspaceBeamformer` for some `ξ ∈ [0, 1]`. -/
theorem exists_xi_of_isParetoOptimal_instISACRateRegion {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    {q : ℝ × ℝ} (hq : IsParetoOptimal (instISACRateRegion N L p αs hc hs) q) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      q = (sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs),
        commRate p hc (subspaceBeamformer N L p αs ξ hc hs)) := by
  have hmem : q ∈ instSubspaceRateRegion N L p αs hc hs := by
    rw [instSubspaceRateRegion_eq_instISACRateRegion hN hL hp hαs hc0 hs0]
    exact hq.1
  rw [mem_instSubspaceRateRegion_iff] at hmem
  rcases hmem with ⟨ξ, hξ, hq1, hq2⟩
  refine ⟨ξ, hξ, ?_⟩
  set q' : ℝ × ℝ := (sensingRate N L p αs hs (subspaceBeamformer N L p αs ξ hc hs),
    commRate p hc (subspaceBeamformer N L p αs ξ hc hs))
  have hq'_mem : q' ∈ instISACRateRegion N L p αs hc hs := by
    rw [mem_instISACRateRegion_iff]
    exact ⟨subspaceBeamformer N L p αs ξ hc hs,
      subspaceBeamformer_norm_eq_one hN hL hp hαs hξ hc0 hs0,
      ⟨sensingRate_nonneg N L hp.le hαs.le hs _, le_rfl⟩,
      ⟨commRate_nonneg hp.le hc _, le_rfl⟩⟩
  exact (hq.2 q' hq'_mem hq1.2 hq2.2).symm

/-! ### Pointwise Sandwich Inequalities and Endpoints -/

/-- Instantaneous communication rate lower bound: `R_c^s(h_c) ≤ R_c^α(h_c)`. -/
theorem scInstCommRate_le_paretoInstCommRate {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    scInstCommRate p hs hc ≤ paretoInstCommRate N L p αs α hs hc := by
  obtain ⟨ξ, hξ, _, hc_eq⟩ := exists_xi_paretoBeamformer_rates_eq hN hL hp hαs hα hc0 hs0
  rw [paretoInstCommRate_def, hc_eq, ← commRate_subspaceBeamformer_zero (N := N) (L := L) p αs]
  exact monotoneOn_commRate_subspaceBeamformer hN hL hp hαs hc0 hs0 ⟨le_rfl, zero_le_one⟩ hξ hξ.1

/-- Instantaneous communication rate upper bound: `R_c^α(h_c) ≤ R_c^c(h_c)`. -/
theorem paretoInstCommRate_le_ccInstCommRate {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    paretoInstCommRate N L p αs α hs hc ≤ ccInstCommRate p hc := by
  rw [paretoInstCommRate_def]
  exact pareto_commRate_le_ccInstCommRate hp
    (paretoBeamformer_norm_eq_one hN hL hp hαs hα hc0 hs0)

/-- Instantaneous sensing rate lower bound: `R_s^c(h_c) ≤ R_s^α(h_c)`. -/
theorem ccInstSensingRate_le_paretoInstSensingRate {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    ccInstSensingRate N L p αs hs hc ≤ paretoInstSensingRate N L p αs α hs hc := by
  obtain ⟨ξ, hξ, hs_eq, _⟩ := exists_xi_paretoBeamformer_rates_eq hN hL hp hαs hα hc0 hs0
  rw [paretoInstSensingRate_def, hs_eq, ← sensingRate_subspaceBeamformer_one (N := N) (L := L) p αs]
  exact antitoneOn_sensingRate_subspaceBeamformer hN hL hp hαs hc0 hs0 hξ ⟨zero_le_one, le_rfl⟩ hξ.2

/-- Instantaneous sensing rate upper bound: `R_s^α(h_c) ≤ R_s^s`. -/
theorem paretoInstSensingRate_le_scSensingRate {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    paretoInstSensingRate N L p αs α hs hc ≤ scSensingRate N L p αs hs := by
  rw [paretoInstSensingRate_def]
  exact pareto_sensingRate_le_scSensingRate hL hp hαs hs0
    (paretoBeamformer_norm_eq_one hN hL hp hαs hα hc0 hs0)

/-- Endpoint at `α = 0`: `paretoInstCommRate` reduces to `ccInstCommRate`. -/
theorem paretoInstCommRate_zero {M N L : ℕ} (p αs : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstCommRate N L p αs 0 hs hc = ccInstCommRate p hc := by
  rw [paretoInstCommRate_def, paretoBeamformer_eq_ccBeamformer_of_le ⟨le_rfl, zero_le_one⟩
    (Or.inl rfl)]
  by_cases hc0 : hc = 0
  · subst hc0; rw [commRate_def, ccInstCommRate_def]; simp
  · exact pareto_commRate_ccBeamformer hc0

/-- Endpoint at `α = 0`: `paretoInstSensingRate` reduces to `ccInstSensingRate`. -/
theorem paretoInstSensingRate_zero {M N L : ℕ} (p αs : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstSensingRate N L p αs 0 hs hc = ccInstSensingRate N L p αs hs hc := by
  rw [paretoInstSensingRate_def, paretoBeamformer_eq_ccBeamformer_of_le ⟨le_rfl, zero_le_one⟩
    (Or.inl rfl), ccInstSensingRate_def]

/-- Endpoint at `α = 1`: `paretoInstCommRate` reduces to `scInstCommRate`. -/
theorem paretoInstCommRate_one {M N L : ℕ} (p αs : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstCommRate N L p αs 1 hs hc = scInstCommRate p hs hc := by
  rw [paretoInstCommRate_def, paretoBeamformer_eq_scBeamformer_of_le ⟨zero_le_one, le_rfl⟩
    (Or.inl rfl), scInstCommRate_def]

/-- Endpoint at `α = 1`: `paretoInstSensingRate` reduces to `scSensingRate`. -/
theorem paretoInstSensingRate_one {M N L : ℕ} (p αs : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstSensingRate N L p αs 1 hs hc = scSensingRate N L p αs hs := by
  rw [paretoInstSensingRate_def, paretoBeamformer_eq_scBeamformer_of_le ⟨zero_le_one, le_rfl⟩
    (Or.inl rfl), scSensingRate_def]

/-! ### Measurability and Integrability of Pareto-Optimal Rates -/

private lemma continuous_commRate_uncurry {M : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun q : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) ↦
      commRate p q.1 q.2) := by
  have hinner : Continuous (fun q : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) ↦
      1 + p * ‖inner ℂ q.2 q.1‖ ^ 2) :=
    continuous_const.add (continuous_const.mul
      ((continuous_inner.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2))
  have hlog : Continuous (fun q : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) ↦
      Real.log (1 + p * ‖inner ℂ q.2 q.1‖ ^ 2) / Real.log 2) :=
    (hinner.log fun q ↦ by positivity).div_const (Real.log 2)
  simpa [commRate_def, Real.logb] using hlog

private lemma continuous_sensingRate {M N L : ℕ} {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Continuous (fun w : EuclideanSpace ℂ (Fin M) ↦ sensingRate N L p αs hs w) := by
  have hc_nn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  have hinner : Continuous (fun w : EuclideanSpace ℂ (Fin M) ↦
      1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2) :=
    continuous_const.add (continuous_const.mul
      ((continuous_id.inner continuous_const).norm.pow 2))
  have hlog : Continuous (fun w : EuclideanSpace ℂ (Fin M) ↦
      (L : ℝ)⁻¹ * (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2) / Real.log 2)) :=
    continuous_const.mul ((hinner.log fun w ↦ by positivity).div_const (Real.log 2))
  simpa [sensingRate_def, Real.logb] using hlog

private lemma bddAbove_paretoFeasibleSet {M N L : ℕ} {p αs α : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    BddAbove {r : ℝ | ∃ w, IsParetoFeasible N L p αs α hc hs w r} := by
  refine ⟨(L : ℝ)⁻¹ * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) +
    Real.logb 2 (1 + p * ‖hc‖ ^ 2), ?_⟩
  rintro r ⟨w, hw⟩
  rw [isParetoFeasible_iff] at hw
  have hcs_c : ‖inner ℂ w hc‖ ^ 2 ≤ ‖hc‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) w hc
    rw [hw.1, one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcs_s : ‖inner ℂ w hs‖ ^ 2 ≤ ‖hs‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) w hs
    rw [hw.1, one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcomm : commRate p hc w ≤ Real.logb 2 (1 + p * ‖hc‖ ^ 2) := by
    rw [commRate_def]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hcs_c hp])
  have hsens : sensingRate N L p αs hs w ≤
      (L : ℝ)⁻¹ * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) := by
    rw [sensingRate_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hc_nn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hcs_s hc_nn])
  linarith [hw.2.1, hw.2.2]

private lemma le_paretoOptRate_iff_exists_sphere {M N L : ℕ} (hM : 1 ≤ M)
    {p αs α R : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    R ≤ paretoOptRate N L p αs α hc hs ↔
      ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1,
        α * R ≤ sensingRate N L p αs hs w ∧ (1 - α) * R ≤ commRate p hc w := by
  set S : Set ℝ := {r : ℝ | ∃ w, IsParetoFeasible N L p αs α hc hs w r}
  have hbdd : BddAbove S := bddAbove_paretoFeasibleSet hp hαs hc hs
  have hne : S.Nonempty := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ), (isParetoFeasible_iff ..).mpr ?_⟩
    refine ⟨by simp, ?_, ?_⟩
    · rw [mul_zero]; exact sensingRate_nonneg N L hp hαs hs _
    · rw [mul_zero]; exact commRate_nonneg hp hc _
  constructor
  · intro hR
    rw [paretoOptRate_def] at hR
    obtain ⟨r, _, hr_tend, hr_mem⟩ := exists_seq_tendsto_sSup hne hbdd
    choose w hw using hr_mem
    have hw_sph : ∀ n, w n ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1 := by
      intro n
      rw [Metric.mem_sphere, dist_zero_right]
      exact ((isParetoFeasible_iff ..).mp (hw n)).1
    obtain ⟨w₀, hw₀_sph, φ, hφ_mono, hw_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin M)) 1).tendsto_subseq hw_sph
    have hr_sub : Tendsto (r ∘ φ) atTop (𝓝 (sSup S)) := hr_tend.comp hφ_mono.tendsto_atTop
    have hsens_lim : α * sSup S ≤ sensingRate N L p αs hs w₀ := by
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hr_sub)
        ((continuous_sensingRate hp hαs hs).continuousAt.tendsto.comp hw_tend) ?_
      exact Filter.Eventually.of_forall fun k ↦ ((isParetoFeasible_iff ..).mp (hw (φ k))).2.1
    have hcomm_lim : (1 - α) * sSup S ≤ commRate p hc w₀ := by
      have hc_cont : Continuous (fun x : EuclideanSpace ℂ (Fin M) ↦ commRate p hc x) :=
        (continuous_commRate_uncurry hp).comp (continuous_const.prodMk continuous_id)
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hr_sub)
        (hc_cont.continuousAt.tendsto.comp hw_tend) ?_
      exact Filter.Eventually.of_forall fun k ↦ ((isParetoFeasible_iff ..).mp (hw (φ k))).2.2
    exact ⟨w₀, hw₀_sph, (mul_le_mul_of_nonneg_left hR hα.1).trans hsens_lim,
      (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hα.2)).trans hcomm_lim⟩
  · rintro ⟨w, hw_sph, h1, h2⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    rw [paretoOptRate_def]
    exact le_csSup hbdd ⟨w, (isParetoFeasible_iff ..).mpr ⟨hw_sph, h1, h2⟩⟩

/-- For `M ≥ 1`, `p ≥ 0`, `α_s ≥ 0`, and `α ∈ [0, 1]`, the optimal rate-profile value
`h_c ↦ paretoOptRate N L p α_s α h_c h_s` is Borel measurable (in fact upper semicontinuous). -/
theorem measurable_paretoOptRate {M N L : ℕ} (hM : 1 ≤ M)
    {p αs α : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ paretoOptRate N L p αs α hc hs) := by
  refine measurable_of_Ici fun R ↦ ?_
  have hclosed : IsClosed ((fun hc : EuclideanSpace ℂ (Fin M) ↦
      paretoOptRate N L p αs α hc hs) ⁻¹' Set.Ici R) := by
    refine IsSeqClosed.isClosed fun hc hc₀ hmem hhc_tend ↦ ?_
    have hex : ∀ n, ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1,
        α * R ≤ sensingRate N L p αs hs w ∧ (1 - α) * R ≤ commRate p (hc n) w :=
      fun n ↦ (le_paretoOptRate_iff_exists_sphere hM hp hαs hα (hc n) hs).mp (hmem n)
    choose w hw_sph hw_s hw_c using hex
    obtain ⟨w₀, hw₀_sph, φ, hφ_mono, hw_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin M)) 1).tendsto_subseq hw_sph
    have hhc_sub : Tendsto (hc ∘ φ) atTop (𝓝 hc₀) := hhc_tend.comp hφ_mono.tendsto_atTop
    have hsens : α * R ≤ sensingRate N L p αs hs w₀ :=
      ge_of_tendsto ((continuous_sensingRate hp hαs hs).continuousAt.tendsto.comp hw_tend)
        (Filter.Eventually.of_forall fun k ↦ hw_s (φ k))
    have hcomm : (1 - α) * R ≤ commRate p hc₀ w₀ :=
      ge_of_tendsto
        ((continuous_commRate_uncurry hp).continuousAt.tendsto.comp (hhc_sub.prodMk_nhds hw_tend))
        (Filter.Eventually.of_forall fun k ↦ hw_c (φ k))
    exact (le_paretoOptRate_iff_exists_sphere hM hp hαs hα hc₀ hs).mpr ⟨w₀, hw₀_sph, hsens, hcomm⟩
  exact hclosed.measurableSet

private lemma measurable_ccInstCommRate {M : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Measurable (ccInstCommRate p : EuclideanSpace ℂ (Fin M) → ℝ) := by
  have hcont : Continuous (fun hc : EuclideanSpace ℂ (Fin M) ↦
      Real.log (1 + p * ‖hc‖ ^ 2) / Real.log 2) :=
    ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).log
      fun hc ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (sq_nonneg _))).ne').div_const
      (Real.log 2)
  have hfn : (ccInstCommRate p : EuclideanSpace ℂ (Fin M) → ℝ) =
      fun hc ↦ Real.log (1 + p * ‖hc‖ ^ 2) / Real.log 2 := by
    ext hc; rw [ccInstCommRate_def, Real.logb]
  rw [hfn]
  exact hcont.measurable

private lemma measurable_ccInstSensingRate {M N L : ℕ} (p αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (ccInstSensingRate N L p αs hs) := by
  have hmeas_cc :
      Measurable (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) := by
    have hfn : (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) =
        fun hc ↦ (‖hc‖⁻¹ : ℝ) • hc := by
      ext hc; rw [ccBeamformer_def]
    rw [hfn]
    exact continuous_norm.measurable.inv.smul measurable_id
  have h1 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2) :=
    ((continuous_inner.comp (continuous_fst.prodMk continuous_snd)).measurable.comp
      (hmeas_cc.prodMk measurable_const)).norm.pow_const 2
  have hfn : ccInstSensingRate N L p αs hs =
      fun hc : EuclideanSpace ℂ (Fin M) ↦
        (L : ℝ)⁻¹ * (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs *
          ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2) / Real.log 2) := by
    ext hc; rw [ccInstSensingRate_def, sensingRate_def, Real.logb]
  rw [hfn]
  exact measurable_const.mul
    ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul h1))).div_const
      (Real.log 2))

private lemma measurable_scInstCommRate {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (scInstCommRate p hs) := by
  have hfn : scInstCommRate p hs = fun hc ↦ commRate p hc (scBeamformer hs) := by
    ext hc; rw [scInstCommRate_def]
  rw [hfn]
  exact ((continuous_commRate_uncurry hp).comp (continuous_id.prodMk continuous_const)).measurable

/-- The Pareto-optimal instantaneous communication rate is Borel measurable in `h_c`. -/
theorem measurable_paretoInstCommRate {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Measurable (paretoInstCommRate N L p αs α hs) := by
  classical
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · have hfn : paretoInstCommRate N L p αs 0 hs = ccInstCommRate p := by
      ext hc; exact paretoInstCommRate_zero p αs hs hc
    rw [hfn]; exact measurable_ccInstCommRate hp.le
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have hfn : paretoInstCommRate N L p αs 1 hs = scInstCommRate p hs := by
      ext hc; exact paretoInstCommRate_one p αs hs hc
    rw [hfn]; exact measurable_scInstCommRate hp.le hs
  set A : Set (EuclideanSpace ℂ (Fin M)) :=
    {hc | α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤ ccInstSensingRate N L p αs hs hc}
  set B : Set (EuclideanSpace ℂ (Fin M)) :=
    {hc | (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc}
  have hA : MeasurableSet A := by
    have hLhs : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
        α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))) := by
      have hfn : (fun hc : EuclideanSpace ℂ (Fin M) ↦
          α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))) =
          fun hc ↦ α * (ccInstCommRate p hc / (1 - α)) := by
        ext hc; rw [ccInstCommRate_def, paretoAlpha11_def]
      rw [hfn]
      exact measurable_const.mul ((measurable_ccInstCommRate hp.le).div_const (1 - α))
    exact measurableSet_le hLhs (measurable_ccInstSensingRate p αs hs)
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_scInstCommRate hp.le hs)
  have hfn : paretoInstCommRate N L p αs α hs =
      Set.piecewise ({0} : Set (EuclideanSpace ℂ (Fin M)))
        (fun _ ↦ paretoInstCommRate N L p αs α hs 0)
        (Set.piecewise A (ccInstCommRate p)
          (Set.piecewise B (scInstCommRate p hs)
            (fun hc ↦ (1 - α) * paretoOptRate N L p αs α hc hs))) := by
    ext hc
    by_cases hc0 : hc = 0
    · simp [Set.piecewise, hc0]
    · simp only [Set.piecewise, Set.mem_singleton_iff, hc0, ↓reduceIte]
      by_cases h1 : hc ∈ A
      · simp only [h1, ↓reduceIte]
        rw [paretoInstCommRate_def,
          paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inr ⟨hα1, h1⟩),
          pareto_commRate_ccBeamformer hc0]
      · simp only [h1, ↓reduceIte]
        have hcc : ccInstSensingRate N L p αs hs hc <
            α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) := not_le.mp h1
        by_cases h2 : hc ∈ B
        · simp only [h2, ↓reduceIte]
          rw [paretoInstCommRate_def,
            paretoBeamformer_eq_scBeamformer_of_le hα (Or.inr ⟨hα0, hcc, h2⟩), scInstCommRate_def]
        · simp only [h2, ↓reduceIte]
          have hsc : scInstCommRate p hs hc <
              (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) :=
            not_le.mp h2
          rw [paretoInstCommRate_def]
          exact (paretoBeamformer_interior_rates_eq hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).2
  rw [hfn]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const
    (Measurable.piecewise hA (measurable_ccInstCommRate hp.le)
      (Measurable.piecewise hB (measurable_scInstCommRate hp.le hs)
        (measurable_const.mul (measurable_paretoOptRate hM hp.le hαs.le hα hs))))

/-- The Pareto-optimal instantaneous sensing rate is Borel measurable in `h_c`. -/
theorem measurable_paretoInstSensingRate {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Measurable (paretoInstSensingRate N L p αs α hs) := by
  classical
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · have hfn : paretoInstSensingRate N L p αs 0 hs = ccInstSensingRate N L p αs hs := by
      ext hc; exact paretoInstSensingRate_zero p αs hs hc
    rw [hfn]; exact measurable_ccInstSensingRate p αs hs
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have hfn : paretoInstSensingRate N L p αs 1 hs = fun _ ↦ scSensingRate N L p αs hs := by
      ext hc; exact paretoInstSensingRate_one p αs hs hc
    rw [hfn]; exact measurable_const
  set A : Set (EuclideanSpace ℂ (Fin M)) :=
    {hc | α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤ ccInstSensingRate N L p αs hs hc}
  set B : Set (EuclideanSpace ℂ (Fin M)) :=
    {hc | (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc}
  have hA : MeasurableSet A := by
    have hLhs : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
        α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))) := by
      have hfn : (fun hc : EuclideanSpace ℂ (Fin M) ↦
          α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))) =
          fun hc ↦ α * (ccInstCommRate p hc / (1 - α)) := by
        ext hc; rw [ccInstCommRate_def, paretoAlpha11_def]
      rw [hfn]
      exact measurable_const.mul ((measurable_ccInstCommRate hp.le).div_const (1 - α))
    exact measurableSet_le hLhs (measurable_ccInstSensingRate p αs hs)
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_scInstCommRate hp.le hs)
  have hfn : paretoInstSensingRate N L p αs α hs =
      Set.piecewise ({0} : Set (EuclideanSpace ℂ (Fin M)))
        (fun _ ↦ paretoInstSensingRate N L p αs α hs 0)
        (Set.piecewise A (ccInstSensingRate N L p αs hs)
          (Set.piecewise B (fun _ ↦ scSensingRate N L p αs hs)
            (fun hc ↦ α * paretoOptRate N L p αs α hc hs))) := by
    ext hc
    by_cases hc0 : hc = 0
    · simp [Set.piecewise, hc0]
    · simp only [Set.piecewise, Set.mem_singleton_iff, hc0, ↓reduceIte]
      by_cases h1 : hc ∈ A
      · simp only [h1, ↓reduceIte]
        rw [paretoInstSensingRate_def,
          paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inr ⟨hα1, h1⟩), ccInstSensingRate_def]
      · simp only [h1, ↓reduceIte]
        have hcc : ccInstSensingRate N L p αs hs hc <
            α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) := not_le.mp h1
        by_cases h2 : hc ∈ B
        · simp only [h2, ↓reduceIte]
          rw [paretoInstSensingRate_def,
            paretoBeamformer_eq_scBeamformer_of_le hα (Or.inr ⟨hα0, hcc, h2⟩), scSensingRate_def]
        · simp only [h2, ↓reduceIte]
          have hsc : scInstCommRate p hs hc <
              (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) :=
            not_le.mp h2
          rw [paretoInstSensingRate_def]
          exact (paretoBeamformer_interior_rates_eq hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  rw [hfn]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const
    (Measurable.piecewise hA (measurable_ccInstSensingRate p αs hs)
      (Measurable.piecewise hB measurable_const
        (measurable_const.mul (measurable_paretoOptRate hM hp.le hαs.le hα hs))))

/-- The Pareto-optimal instantaneous communication rate is integrable under the Rayleigh fading
channel measure `rayleighChannelMeasure M α_c`. -/
theorem integrable_paretoInstCommRate {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αc αs α : ℝ} (hp : 0 < p) (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Integrable (paretoInstCommRate N L p αs α hs) (rayleighChannelMeasure M αc) := by
  have hmeas : AEStronglyMeasurable (paretoInstCommRate N L p αs α hs)
      (rayleighChannelMeasure M αc) :=
    (measurable_paretoInstCommRate hM hN hL hp hαs hα hs0).aestronglyMeasurable
  refine (integrable_ccInstCommRate (by omega) hαc hp.le).mono' hmeas ?_
  filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
  rw [Real.norm_of_nonneg (by rw [paretoInstCommRate_def]; exact commRate_nonneg hp.le hc _)]
  exact paretoInstCommRate_le_ccInstCommRate hN hL hp hαs hα hc0 hs0

/-- The Pareto-optimal instantaneous sensing rate is integrable under the Rayleigh fading
channel measure `rayleighChannelMeasure M α_c`. -/
theorem integrable_paretoInstSensingRate {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αc αs α : ℝ} (hp : 0 < p) (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Integrable (paretoInstSensingRate N L p αs α hs) (rayleighChannelMeasure M αc) := by
  have hmeas : AEStronglyMeasurable (paretoInstSensingRate N L p αs α hs)
      (rayleighChannelMeasure M αc) :=
    (measurable_paretoInstSensingRate hM hN hL hp hαs hα hs0).aestronglyMeasurable
  refine (integrable_const (scSensingRate N L p αs hs)).mono' hmeas ?_
  filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
  rw [Real.norm_of_nonneg
    (by rw [paretoInstSensingRate_def]; exact sensingRate_nonneg N L hp.le hαs.le hs _)]
  exact paretoInstSensingRate_le_scSensingRate hN hL hp hαs hα hc0 hs0

/-- Concrete non-degenerate witness (`M = 2`, `N = 1`, `L = 1`, `p = 1`, `α_s = 1`, orthogonal
unit channels `h_c = e_0` and `h_s = e_1`, midpoint subspace parameter `ξ = 1 / 2`) proving that
`IsParetoOptimal (instISACRateRegion 1 1 1 1 h_c h_s) q` is jointly inhabited at a strictly
positive interior rate pair `q = (log_2(3 / 2), log_2(3 / 2))`. -/
theorem isParetoOptimal_instISACRateRegion_nonvacuous_witness :
    let hc : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let hs : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let q : ℝ × ℝ :=
      (sensingRate 1 1 1 1 hs (subspaceBeamformer 1 1 1 1 (1 / 2) hc hs),
       commRate 1 hc (subspaceBeamformer 1 1 1 1 (1 / 2) hc hs))
    hc ≠ 0 ∧ hs ≠ 0 ∧ 0 < q.1 ∧ 0 < q.2 ∧
      IsParetoOptimal (instISACRateRegion 1 1 1 1 hc hs) q := by
  intro hc hs q
  have hhc_norm : ‖hc‖ = 1 := by simp [hc]
  have hhs_norm : ‖hs‖ = 1 := by simp [hs]
  have hc0 : hc ≠ 0 := by intro h; simp [h] at hhc_norm
  have hs0 : hs ≠ 0 := by intro h; simp [h] at hhs_norm
  have horth : inner ℂ hc hs = 0 := by
    simp [hc, hs, EuclideanSpace.inner_single_left]
  have hξ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsq_hc : ‖inner ℂ (subspaceBeamformer 1 1 1 1 (1 / 2) hc hs) hc‖ ^ 2 = 1 / 2 := by
    have h := norm_inner_subspaceBeamformer_hc_sq (N := 1) (L := 1) le_rfl le_rfl
      zero_lt_one zero_lt_one hξ hc0 hs0
    dsimp only at h
    rw [hhc_norm, hhs_norm, horth] at h
    norm_num at h
    exact h
  have hsq_hs : ‖inner ℂ (subspaceBeamformer 1 1 1 1 (1 / 2) hc hs) hs‖ ^ 2 = 1 / 2 := by
    have h := norm_inner_subspaceBeamformer_hs_sq (N := 1) (L := 1) le_rfl le_rfl
      zero_lt_one zero_lt_one hξ hc0 hs0
    dsimp only at h
    rw [hhc_norm, hhs_norm, horth] at h
    norm_num at h
    exact h
  have hq1 : q.1 = Real.logb 2 (3 / 2) := by
    dsimp only [q]
    rw [sensingRate_def, hsq_hs]
    norm_num
  have hq2 : q.2 = Real.logb 2 (3 / 2) := by
    dsimp only [q]
    rw [commRate_def, hsq_hc]
    norm_num
  have hlog_pos : 0 < Real.logb 2 (3 / 2) := Real.logb_pos one_lt_two (by norm_num)
  refine ⟨hc0, hs0, hq1 ▸ hlog_pos, hq2 ▸ hlog_pos, ?_⟩
  rw [isParetoOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_instISACRateRegion_iff]
    exact ⟨subspaceBeamformer 1 1 1 1 (1 / 2) hc hs,
      subspaceBeamformer_norm_eq_one le_rfl le_rfl zero_lt_one zero_lt_one hξ hc0 hs0,
      ⟨(hq1 ▸ hlog_pos).le, le_rfl⟩, ⟨(hq2 ▸ hlog_pos).le, le_rfl⟩⟩
  · intro q' hq' hle1 hle2
    rw [mem_instISACRateRegion_iff] at hq'
    rcases hq' with ⟨w, hw, hq'1, hq'2⟩
    have hparseval : ‖inner ℂ w hc‖ ^ 2 + ‖inner ℂ w hs‖ ^ 2 = 1 := by
      have h0 : ‖inner ℂ w hc‖ = ‖w.ofLp 0‖ := by
        rw [norm_inner_symm]
        simp [hc, EuclideanSpace.inner_single_left]
      have h1 : ‖inner ℂ w hs‖ = ‖w.ofLp 1‖ := by
        rw [norm_inner_symm]
        simp [hs, EuclideanSpace.inner_single_left]
      rw [h0, h1]
      have hsum : ∑ i : Fin 2, ‖w.ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
      simpa [Fin.sum_univ_two] using hsum
    have hs_le : q'.1 ≤ Real.logb 2 (1 + ‖inner ℂ w hs‖ ^ 2) := by
      simpa [sensingRate_def] using hq'1.2
    have hc_le : q'.2 ≤ Real.logb 2 (1 + ‖inner ℂ w hc‖ ^ 2) := by
      simpa [commRate_def] using hq'2.2
    have hw_hs_ge : (1 / 2 : ℝ) ≤ ‖inner ℂ w hs‖ ^ 2 := by
      have hlog : Real.logb 2 (3 / 2) ≤ Real.logb 2 (1 + ‖inner ℂ w hs‖ ^ 2) :=
        (hq1 ▸ hle1).trans hs_le
      have hle : (3 / 2 : ℝ) ≤ 1 + ‖inner ℂ w hs‖ ^ 2 := by
        by_contra hlt
        push Not at hlt
        have := Real.logb_lt_logb one_lt_two (by positivity) hlt
        linarith
      linarith
    have hw_hc_ge : (1 / 2 : ℝ) ≤ ‖inner ℂ w hc‖ ^ 2 := by
      have hlog : Real.logb 2 (3 / 2) ≤ Real.logb 2 (1 + ‖inner ℂ w hc‖ ^ 2) :=
        (hq2 ▸ hle2).trans hc_le
      have hle : (3 / 2 : ℝ) ≤ 1 + ‖inner ℂ w hc‖ ^ 2 := by
        by_contra hlt
        push Not at hlt
        have := Real.logb_lt_logb one_lt_two (by positivity) hlt
        linarith
      linarith
    have hw_hs_eq : ‖inner ℂ w hs‖ ^ 2 = 1 / 2 := by linarith
    have hw_hc_eq : ‖inner ℂ w hc‖ ^ 2 = 1 / 2 := by linarith
    have hq'1_eq : q'.1 = q.1 := by
      rw [hw_hs_eq] at hs_le
      have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h32, ← hq1] at hs_le
      exact le_antisymm hs_le hle1
    have hq'2_eq : q'.2 = q.2 := by
      rw [hw_hc_eq] at hc_le
      have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h32, ← hq2] at hc_le
      exact le_antisymm hc_le hle2
    exact Prod.ext hq'1_eq hq'2_eq

end

end Papers.arxiv_2307_15023
