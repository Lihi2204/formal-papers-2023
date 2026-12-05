module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.ViscosityOps

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Viscosity Stability as $p \to \infty$ for Fractional $p$-Laplacian Equations

Asymptotic limits of positive and negative integral parts of the fractional $p$-Laplacian and
viscosity stability as $p_n \to \infty$ for fractional $p$-harmonic and eigenvalue equations,
supporting H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems
and variations* (`arXiv:2304.00315`).

## Main results

- `LInfPlus_eq_neg_LInfMinusLiteral`, `LInfMinus_eq_neg_LInfPlusLiteral`,
  `LInf_eq_neg_LInfLiteral`: sign relations between the Lindgren–Lindqvist and literal operators.
- `posPartInt`, `negPartInt`, `fracPLapPointwise_eq_posPartInt_sub_negPartInt`,
  `tendsto_posPartInt`, `tendsto_negPartInt`: decomposition and $p_n \to \infty$ limits.
- `visc_limit_eigenvalue`, `visc_limit_harmonic`: viscosity stability as $p_n \to \infty$.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Private Helpers -/

private theorem signedPow_eq_pos_sub_neg {p : ℝ} (hp : 1 < p) (a : ℝ) :
    signedPow p a = (max a 0) ^ (p - 1) - (max (-a) 0) ^ (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [max_eq_right ha.le, max_eq_left (by linarith), Real.zero_rpow hp1, zero_sub]
    have h := signedPow_of_pos (p := p) (neg_pos.mpr ha)
    rw [signedPow_neg] at h; linarith
  · simp [Real.zero_rpow hp1]
  · rw [max_eq_left ha.le, max_eq_right (by linarith), Real.zero_rpow hp1, sub_zero]
    exact signedPow_of_pos ha

private theorem hasCompactSupport_of_memC0 (hΩb : Bornology.IsBounded Ω) {ψ : Rn N → ℝ}
    (hψ : MemC0 Ω ψ) : HasCompactSupport ψ :=
  HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure fun x hx ↦
    subset_closure (by by_contra h; exact hx (((memC0_iff Ω ψ).mp hψ).2 x h))

private theorem one_lt_of_inv_one_sub_lt {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) : 1 < p :=
  ((one_lt_div (sub_pos.mpr hσ1)).mpr (by linarith)).trans hp

private theorem one_lt_one_sub_mul {σ p : ℝ} (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p) :
    1 < (1 - σ) * p := by
  have := (div_lt_iff₀ (sub_pos.mpr hσ1)).mp hp; linarith

private theorem exists_unit_vec [NeZero N] : ∃ e : Rn N, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ 1, by simp⟩

private theorem nonneg_of_lip [NeZero N] {φ : Rn N → ℝ} {L : ℝ}
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) : 0 ≤ L := by
  obtain ⟨e, he⟩ := exists_unit_vec (N := N)
  have h := hφL e 0; rw [sub_zero, he, mul_one] at h; exact (abs_nonneg _).trans h

private theorem nonneg_of_bound {φ : Rn N → ℝ} {M : ℝ} (hφM : ∀ x, |φ x| ≤ M) : 0 ≤ M :=
  (abs_nonneg (φ 0)).trans (hφM 0)


/-! ### Hölder $\infty$-Laplacian Sign Relations and $p \to \infty$ Asymptotics -/

/-- Sign relation $L_{\sigma,\infty}^+ u = -\mathcal{L}_{\sigma,\infty}^- u$. -/
theorem LInfPlus_eq_neg_LInfMinusLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfPlus σ u x = -LInfMinusLiteral σ u x := by
  rw [LInfPlus_def, LInfMinusLiteral_def, ← Real.sSup_neg]
  congr 1; ext r; simp only [Set.mem_neg, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ring⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [← neg_eq_iff_eq_neg.mpr h]; ring⟩

/-- Sign relation $L_{\sigma,\infty}^- u = -\mathcal{L}_{\sigma,\infty}^+ u$. -/
theorem LInfMinus_eq_neg_LInfPlusLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfMinus σ u x = -LInfPlusLiteral σ u x := by
  rw [LInfMinus_def, LInfPlusLiteral_def, ← Real.sInf_neg]
  congr 1; ext r; simp only [Set.mem_neg, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ring⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [← neg_eq_iff_eq_neg.mpr h]; ring⟩

/-- Sign relation $L_{\sigma,\infty} u = -\mathcal{L}_{\sigma,\infty} u$. -/
theorem LInf_eq_neg_LInfLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInf σ u x = -LInfLiteral σ u x := by
  rw [LInf_def, LInfLiteral_def, LInfPlus_eq_neg_LInfMinusLiteral,
    LInfMinus_eq_neg_LInfPlusLiteral]; ring

/-- Positive integral part
$\left(2 \int_{\mathbb{R}^N} \frac{(\varphi(x) - \varphi(y))_+^{p-1}}
{|x - y|^{N + \sigma p}}\,\mathrm{d}y\right)^{1/(p-1)}$. -/
noncomputable def posPartInt (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) : ℝ :=
  (2 * ∫ y : Rn N, (max (φ x - φ y) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1))

theorem posPartInt_def (σ p : ℝ) (φ : Rn N → ℝ) :
    posPartInt σ p φ = fun x ↦
      (2 * ∫ y : Rn N, (max (φ x - φ y) 0) ^ (p - 1) /
        ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1)) := by rfl

@[simp]
theorem posPartInt_apply (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    posPartInt σ p φ x =
      (2 * ∫ y : Rn N, (max (φ x - φ y) 0) ^ (p - 1) /
        ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1)) := by rfl

/-- Negative integral part
$\left(2 \int_{\mathbb{R}^N} \frac{(\varphi(y) - \varphi(x))_+^{p-1}}
{|x - y|^{N + \sigma p}}\,\mathrm{d}y\right)^{1/(p-1)}$. -/
noncomputable def negPartInt (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) : ℝ :=
  (2 * ∫ y : Rn N, (max (φ y - φ x) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1))

theorem negPartInt_def (σ p : ℝ) (φ : Rn N → ℝ) :
    negPartInt σ p φ = fun x ↦
      (2 * ∫ y : Rn N, (max (φ y - φ x) 0) ^ (p - 1) /
        ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1)) := by rfl

@[simp]
theorem negPartInt_apply (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    negPartInt σ p φ x =
      (2 * ∫ y : Rn N, (max (φ y - φ x) 0) ^ (p - 1) /
        ‖x - y‖ ^ ((N : ℝ) + σ * p)) ^ (1 / (p - 1)) := by rfl

private theorem posPartInt_nonneg (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    0 ≤ posPartInt σ p φ x := by
  rw [posPartInt_apply]
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦
    div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))) _

private theorem negPartInt_nonneg (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    0 ≤ negPartInt σ p φ x := by
  rw [negPartInt_apply]
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦
    div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))) _

private theorem integrable_posPartKernel [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) {φ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) (x : Rn N) :
    Integrable (fun y : Rn N ↦
      (max (φ x - φ y) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) volume := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hm : Measurable (fun y : Rn N ↦
      (max (φ x - φ y) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) :=
    (((continuous_const.sub hφc).max continuous_const).measurable.pow_const _).div
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _)
  refine (integrable_fracPLapKernel hσ0 hσ1 hp hφc hφL hφM x).norm.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_signedPow _ hp1,
    abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) (by linarith))
    (abs_nonneg _)

/-- Decomposition of the pointwise fractional $p$-Laplacian into positive and negative parts. -/
theorem fracPLapPointwise_eq_posPartInt_sub_negPartInt [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p) {φ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) (x : Rn N) :
    fracPLapPointwise σ p φ x =
      posPartInt σ p φ x ^ (p - 1) - negPartInt σ p φ x ^ (p - 1) := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hpos := integrable_posPartKernel hσ0 hσ1 hp hφc hφL hφM x
  have hneg : Integrable (fun y : Rn N ↦
      (max (φ y - φ x) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) volume := by
    have h := integrable_posPartKernel hσ0 hσ1 hp (φ := -φ) hφc.neg
      (fun a b ↦ by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hφL a b)
      (fun a ↦ by simpa using hφM a) x
    convert h using 1; ext y; simp only [Pi.neg_apply]; ring_nf
  have hIpos : 0 ≤ 2 * ∫ y : Rn N,
      (max (φ x - φ y) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p) :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hIneg : 0 ≤ 2 * ∫ y : Rn N,
      (max (φ y - φ x) 0) ^ (p - 1) / ‖x - y‖ ^ ((N : ℝ) + σ * p) :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  rw [posPartInt_apply, negPartInt_apply, ← Real.rpow_mul hIpos, ← Real.rpow_mul hIneg,
    one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one, Real.rpow_one, ← mul_sub,
    ← integral_sub hpos hneg, fracPLapPointwise_def]
  congr 2; ext y; rw [signedPow_eq_pos_sub_neg hp1, neg_sub, sub_div]

private theorem bddAbove_holderQuot_of_lip_bdd [NeZero N] {σ L M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {φ : Rn N → ℝ} (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) (x : Rn N) :
    BddAbove ((fun y ↦ (φ x - φ y) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x}) := by
  have hL := nonneg_of_lip hφL; have hM := nonneg_of_bound hφM
  refine ⟨max L (2 * M), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  rcases le_or_gt ‖x - y‖ 1 with hle | hgt
  · have h1 : (φ x - φ y) / ‖x - y‖ ^ σ ≤ L * ‖x - y‖ ^ (1 - σ) :=
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (hφL x y))
        (Real.rpow_nonneg hpos.le _)).trans_eq
        (by rw [Real.rpow_sub hpos, Real.rpow_one, mul_div_assoc])
    have h2 : ‖x - y‖ ^ (1 - σ) ≤ 1 := Real.rpow_le_one hpos.le hle (by linarith)
    exact (h1.trans (by nlinarith)).trans (le_max_left _ _)
  · have h2 : φ x - φ y ≤ 2 * M :=
      (le_abs_self _).trans ((abs_sub _ _).trans (by linarith [hφM x, hφM y]))
    exact ((div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hpos.le _)).trans
      (div_le_self (by linarith) (Real.one_le_rpow hgt.le hσ0.le))).trans (le_max_right _ _)

private theorem LInfPlusLiteral_nonneg_of_lip_bdd [NeZero N] {σ L M : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {φ : Rn N → ℝ} (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M)
    (x : Rn N) : 0 ≤ LInfPlusLiteral σ φ x := by
  have hbdd := bddAbove_holderQuot_of_lip_bdd hσ0 hσ1 hφL hφM x
  obtain ⟨e, he⟩ := exists_unit_vec (N := N)
  have hseq : ∀ n : ℕ, (-L) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 - σ) ≤ LInfPlusLiteral σ φ x := by
    intro n; set t : ℝ := 1 / ((n : ℝ) + 1); have ht : 0 < t := by positivity
    let y : Rn N := x + t • e
    have hy : y ≠ x := fun heq ↦ by
      have h0 : ‖t • e‖ = 0 := by rw [show t • e = 0 by simpa [y] using heq, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ht.le, he, mul_one] at h0; linarith
    have hnorm : ‖x - y‖ = t := by simp [y, norm_smul, Real.norm_of_nonneg ht.le, he]
    have hle : (φ x - φ y) / ‖x - y‖ ^ σ ≤ LInfPlusLiteral σ φ x := by
      rw [LInfPlusLiteral_def]; exact le_csSup hbdd ⟨y, hy, rfl⟩
    refine le_trans ?_ hle; rw [hnorm]
    have h1 : -(L * t) ≤ φ x - φ y := by have := (abs_le.mp (hφL x y)).1; rwa [hnorm] at this
    exact (by rw [Real.rpow_sub ht, Real.rpow_one]; ring :
      (-L) * t ^ (1 - σ) = -(L * t) / t ^ σ).trans_le
      (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg ht.le _))
  have htend : Tendsto (fun n : ℕ ↦ (-L) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 - σ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 - σ)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 1 - σ ≠ 0)] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (p := 1 - σ) (Or.inr (by linarith)))
    simpa [neg_mul] using (tendsto_const_nhds (x := -L)).mul h2
  exact le_of_tendsto' htend hseq

private theorem tendsto_const_rpow_inv_sub_one {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {C : ℝ} (hC : 0 < C) : Tendsto (fun n ↦ C ^ (1 / (p n - 1))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n ↦ 1 / (p n - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp.atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv

private theorem rpow_sub_abs_le {σ a b : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ σ - b ^ σ| ≤ |a - b| ^ σ := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hσ0.le)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hσ0.le hσ1.le
    rw [add_sub_cancel] at this; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hσ0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hba) hσ0.le hσ1.le
    rw [add_sub_cancel] at this; linarith

private theorem tendsto_posPartInt_lower [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {z : ℕ → Rn N} {z₀ : Rn N} (hz : Tendsto z atTop (𝓝 z₀))
    {Ψ : ℕ → Rn N → ℝ} {φ : Rn N → ℝ} {L M : ℝ}
    (hΨc : ∀ n, Continuous (Ψ n))
    (hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖)
    (hΨM : ∀ n x, |Ψ n x| ≤ M) (hφc : Continuous φ)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φ x| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, LInfPlusLiteral σ φ z₀ - ε < posPartInt σ (p n) (Ψ n) (z n) := by
  set A : ℝ := LInfPlusLiteral σ φ z₀
  rcases le_or_gt (A - ε / 2) 0 with hle | hpos
  · exact Filter.Eventually.of_forall fun n ↦
      lt_of_lt_of_le (by linarith) (posPartInt_nonneg σ (p n) (Ψ n) (z n))
  · have hne_set : ((fun y ↦ (φ z₀ - φ y) / ‖z₀ - y‖ ^ σ) '' {y : Rn N | y ≠ z₀}).Nonempty := by
      obtain ⟨e, he⟩ := exists_unit_vec (N := N)
      refine ⟨_, ⟨z₀ + e, fun h ↦ ?_, rfl⟩⟩
      have h0 : ‖e‖ = 0 := by rw [show e = 0 by simpa using h, norm_zero]
      linarith
    have hlt_sSup : A - ε / 4 <
        sSup ((fun y ↦ (φ z₀ - φ y) / ‖z₀ - y‖ ^ σ) '' {y : Rn N | y ≠ z₀}) := by
      rw [← LInfPlusLiteral_def]; linarith
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_gt⟩ := exists_lt_of_lt_csSup hne_set hlt_sSup
    have hd0 : 0 < ‖z₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy₀))
    have hcont_q : ContinuousAt (fun w : Rn N × Rn N ↦ (φ w.1 - φ w.2) / ‖w.1 - w.2‖ ^ σ)
        (z₀, y₀) :=
      ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd)).continuousAt.div
        ((continuous_fst.sub continuous_snd).norm.continuousAt.rpow_const (Or.inl hd0.ne'))
        (Real.rpow_pos_of_pos hd0 σ).ne'
    obtain ⟨ρ1, hρ1, hq_ball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_q.eventually (lt_mem_nhds (show A - 3 * ε / 8 < (φ z₀ - φ y₀) / ‖z₀ - y₀‖ ^ σ
        by linarith)))
    set ρ := min ρ1 (‖z₀ - y₀‖ / 4)
    have hρ : 0 < ρ := lt_min hρ1 (by positivity)
    set C0 : ℝ := 2 * volume.real (ball y₀ ρ) / (2 * ‖z₀ - y₀‖) ^ ((N : ℝ) + σ)
    have hC0 : 0 < C0 := by
      have hvol : 0 < volume.real (ball y₀ ρ) :=
        ENNReal.toReal_pos (measure_ball_pos volume y₀ hρ).ne' measure_ball_lt_top.ne
      positivity
    have hC0_tend : Tendsto (fun n ↦ (A - ε / 2) * C0 ^ (1 / (p n - 1))) atTop (𝓝 (A - ε / 2)) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_rpow_inv_sub_one hp hC0)
    filter_upwards [hp.eventually (eventually_gt_atTop (1 / (1 - σ))),
      hz.eventually (Metric.ball_mem_nhds z₀ hρ),
      hunif ((ε / 16) * (‖z₀ - y₀‖ / 2) ^ σ) (by positivity),
      hC0_tend.eventually (lt_mem_nhds (show A - ε < A - ε / 2 by linarith))]
      with n hpn hzn hΨn hC0n
    have hpn1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hpn
    have hint_pos := integrable_posPartKernel hσ0 hσ1 hpn (hΨc n) (hΨL n) (hΨM n) (z n)
    have hball_lb : ∀ y ∈ ball y₀ ρ,
        (A - ε / 2) ^ (p n - 1) / (2 * ‖z₀ - y₀‖) ^ ((N : ℝ) + σ) ≤
          (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) / ‖z n - y‖ ^ ((N : ℝ) + σ * p n) := by
      intro y hy
      have hzn1 : dist (z n) z₀ < ρ1 := lt_of_lt_of_le (mem_ball.mp hzn) (min_le_left _ _)
      have hy1' : dist y y₀ < ρ1 := lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _)
      have hq_gt : A - 3 * ε / 8 < (φ (z n) - φ y) / ‖z n - y‖ ^ σ :=
        hq_ball (y := (z n, y)) (by rw [Prod.dist_eq]; exact max_lt hzn1 hy1')
      have hz1 : ‖z n - z₀‖ < ‖z₀ - y₀‖ / 4 :=
        (dist_eq_norm (z n) z₀ ▸ mem_ball.mp hzn).trans_le (min_le_right _ _)
      have hy1 : ‖y - y₀‖ < ‖z₀ - y₀‖ / 4 :=
        (dist_eq_norm y y₀ ▸ mem_ball.mp hy).trans_le (min_le_right _ _)
      have hnorm_lo : ‖z₀ - y₀‖ / 2 ≤ ‖z n - y‖ := by
        have htri : ‖z₀ - y₀‖ ≤ ‖z n - z₀‖ + ‖z n - y‖ + ‖y - y₀‖ := by
          have h1 := norm_add_le (z₀ - z n) (z n - y)
          have h2 := norm_add_le ((z₀ - z n) + (z n - y)) (y - y₀)
          rw [show (z₀ - z n) + (z n - y) + (y - y₀) = z₀ - y₀ by abel] at h2
          rw [norm_sub_rev z₀ (z n)] at h1; linarith
        linarith
      have hnorm_hi : ‖z n - y‖ ≤ 2 * ‖z₀ - y₀‖ := by
        have h1 := norm_add_le (z n - z₀) (z₀ - y₀)
        have h2 := norm_add_le ((z n - z₀) + (z₀ - y₀)) (y₀ - y)
        rw [show (z n - z₀) + (z₀ - y₀) + (y₀ - y) = z n - y by abel, norm_sub_rev y₀ y] at h2
        linarith
      have hnorm_pos : 0 < ‖z n - y‖ := lt_of_lt_of_le (by positivity) hnorm_lo
      have hdiff_gt : A - ε / 2 ≤ (Ψ n (z n) - Ψ n y) / ‖z n - y‖ ^ σ := by
        have h3 : (φ (z n) - φ y) - (Ψ n (z n) - Ψ n y) ≤ (ε / 8) * (‖z₀ - y₀‖ / 2) ^ σ := by
          linarith [(abs_le.mp (hΨn (z n))).1, (abs_le.mp (hΨn y)).2]
        have h4 : ((φ (z n) - φ y) - (Ψ n (z n) - Ψ n y)) / ‖z n - y‖ ^ σ ≤ ε / 8 :=
          (div_le_div_of_nonneg_right h3 (Real.rpow_nonneg hnorm_pos.le _)).trans
            ((div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) σ)
              (Real.rpow_le_rpow (by positivity) hnorm_lo hσ0.le)).trans_eq
              (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne'))
        rw [sub_div] at h4; linarith
      have hmax_ge : (A - ε / 2) * ‖z n - y‖ ^ σ ≤ max (Ψ n (z n) - Ψ n y) 0 :=
        ((le_div_iff₀ (Real.rpow_pos_of_pos hnorm_pos σ)).mp hdiff_gt).trans (le_max_left _ _)
      calc (A - ε / 2) ^ (p n - 1) / (2 * ‖z₀ - y₀‖) ^ ((N : ℝ) + σ)
          ≤ (A - ε / 2) ^ (p n - 1) / ‖z n - y‖ ^ ((N : ℝ) + σ) := by
            gcongr
        _ = ((A - ε / 2) * ‖z n - y‖ ^ σ) ^ (p n - 1) / ‖z n - y‖ ^ ((N : ℝ) + σ * p n) := by
            rw [Real.mul_rpow hpos.le (Real.rpow_nonneg hnorm_pos.le _),
              ← Real.rpow_mul hnorm_pos.le, div_eq_div_iff (Real.rpow_pos_of_pos hnorm_pos _).ne'
              (Real.rpow_pos_of_pos hnorm_pos _).ne', mul_assoc,
              ← Real.rpow_add hnorm_pos]
            congr 2; ring
        _ ≤ (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) / ‖z n - y‖ ^ ((N : ℝ) + σ * p n) :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) hmax_ge (by linarith))
              (Real.rpow_nonneg hnorm_pos.le _)
    have hint_lb : (A - ε / 2) ^ (p n - 1) * C0 ≤
        2 * ∫ y : Rn N, (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) /
          ‖z n - y‖ ^ ((N : ℝ) + σ * p n) := by
      have hset := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hint_pos.integrableOn measurableSet_ball hball_lb
      have htot := setIntegral_le_integral (s := ball y₀ ρ) hint_pos
        (Filter.Eventually.of_forall fun y ↦
          div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [setIntegral_const, smul_eq_mul] at hset
      have hring : (A - ε / 2) ^ (p n - 1) * C0 = 2 * (volume.real (ball y₀ ρ) *
          ((A - ε / 2) ^ (p n - 1) / (2 * ‖z₀ - y₀‖) ^ ((N : ℝ) + σ))) := by dsimp [C0]; ring
      linarith
    refine hC0n.trans_le ?_; rw [posPartInt_apply]
    have h1 := Real.rpow_le_rpow (by positivity) hint_lb (by positivity : 0 ≤ 1 / (p n - 1))
    rwa [Real.mul_rpow (Real.rpow_nonneg hpos.le _) hC0.le, ← Real.rpow_mul hpos.le,
      mul_one_div_cancel (by linarith : p n - 1 ≠ 0), Real.rpow_one] at h1

private theorem tendsto_posPartInt_upper [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {z : ℕ → Rn N} {z₀ : Rn N} (hz : Tendsto z atTop (𝓝 z₀))
    {Ψ : ℕ → Rn N → ℝ} {φ : Rn N → ℝ} {L M : ℝ}
    (hΨc : ∀ n, Continuous (Ψ n))
    (hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖) (hΨM : ∀ n x, |Ψ n x| ≤ M)
    (hφc : Continuous φ) (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φ x| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, posPartInt σ (p n) (Ψ n) (z n) < LInfPlusLiteral σ φ z₀ + ε := by
  have hL := nonneg_of_lip hφL; have hM := nonneg_of_bound hφM
  set A : ℝ := LInfPlusLiteral σ φ z₀
  have hA0 : 0 ≤ A := LInfPlusLiteral_nonneg_of_lip_bdd hσ0 hσ1 hφL hφM z₀
  have hbddA := bddAbove_holderQuot_of_lip_bdd hσ0 hσ1 hφL hφM z₀
  set B : ℝ := A + ε / 2
  have hB : 0 < B := by dsimp [B]; linarith
  set r : ℝ := min 1 ((B / (L + 1)) ^ (1 / (1 - σ)))
  have hr : 0 < r := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hr_lip : L * r ^ (1 - σ) ≤ B := by
    have h1 : r ^ (1 - σ) ≤ B / (L + 1) :=
      (Real.rpow_le_rpow hr.le (min_le_right _ _) (by linarith)).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one])
    exact (mul_le_mul (by linarith) h1 (Real.rpow_nonneg hr.le _) (by linarith)).trans_eq
      (mul_div_cancel₀ B (by linarith))
  set R : ℝ := max (max 2 (r + 1)) ((2 * M / B + 1) ^ (1 / σ))
  have hR2 : 2 ≤ R := (le_max_left 2 (r + 1)).trans (le_max_left _ _)
  have hR_bdd : 2 * M / R ^ σ ≤ B := by
    have h1 : 2 * M / B + 1 ≤ R ^ σ :=
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ0.ne', Real.rpow_one] :
        2 * M / B + 1 = ((2 * M / B + 1) ^ (1 / σ)) ^ σ).trans_le
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hσ0.le)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) σ)]
    exact ((div_le_iff₀ hB).mp (by linarith)).trans_eq (mul_comm _ _)
  set k₀ : ℝ := 1 / (1 - σ); have hk₀ : 0 < k₀ := by positivity
  have hfin : (Module.finrank ℝ (Rn N) : ℝ) = (N : ℝ) := by
    exact_mod_cast finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)
  have hi1 : IntegrableOn (fun h : Rn N ↦ ‖h‖ ^ (1 - (N : ℝ) - σ)) (ball (0 : Rn N) r) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [hfin]; linarith)
  have hi3 : IntegrableOn (fun h : Rn N ↦ ‖h‖ ^ (-((N : ℝ) + σ)))
      (closedBall (0 : Rn N) (R / 2))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by linarith)).mpr
      (by rw [hfin]; linarith)
  set C1 : ℝ := B ^ (-k₀) * L ^ k₀ * ∫ h in ball (0 : Rn N) r, ‖h‖ ^ (1 - (N : ℝ) - σ)
  set C2 : ℝ := volume.real (ball (0 : Rn N) R) / r ^ ((N : ℝ) + σ)
  set C3 : ℝ := ∫ h in (closedBall (0 : Rn N) (R / 2))ᶜ, ‖h‖ ^ (-((N : ℝ) + σ))
  set Ctot : ℝ := max (2 * (C1 + C2 + C3)) 1
  have hCtot : 0 < Ctot := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCtot_tend : Tendsto (fun n ↦ B * Ctot ^ (1 / (p n - 1))) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_rpow_inv_sub_one hp hCtot)
  have herr_tend : Tendsto (fun n ↦
      |φ (z n) - φ z₀| / r ^ σ + 2 * M * ‖z n - z₀‖ ^ σ / (r / 2) ^ (2 * σ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ |φ (z n) - φ z₀| / r ^ σ) atTop (𝓝 0) := by
      simpa using ((((hφc.tendsto z₀).comp hz).sub
        (tendsto_const_nhds (x := φ z₀))).abs).div_const (r ^ σ)
    have ht2 : Tendsto (fun n ↦ 2 * M * ‖z n - z₀‖ ^ σ / (r / 2) ^ (2 * σ)) atTop (𝓝 0) := by
      have hnz : Tendsto (fun n ↦ ‖z n - z₀‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hz
      have hpow : Tendsto (fun n ↦ ‖z n - z₀‖ ^ σ) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hσ0.ne'] using hnz.rpow_const (p := σ) (Or.inr hσ0.le)
      simpa using (tendsto_const_nhds.mul hpow).div_const ((r / 2) ^ (2 * σ))
    simpa using ht1.add ht2
  filter_upwards [hp.eventually (eventually_gt_atTop (1 + k₀)),
    hz.eventually (Metric.ball_mem_nhds z₀ (half_pos hr)),
    hunif ((ε / 8) * r ^ σ) (by positivity),
    herr_tend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
    hCtot_tend.eventually (gt_mem_nhds (show B < A + ε by dsimp [B]; linarith))]
    with n hpn hzn hΨn herr hCtotn
  have hpn_inv : 1 / (1 - σ) < p n := by dsimp [k₀] at hpn; linarith
  have hpn1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hpn_inv
  let f_shift : Rn N → ℝ := fun h ↦
    (max (Ψ n (z n) - Ψ n (z n - h)) 0) ^ (p n - 1) / ‖h‖ ^ ((N : ℝ) + σ * p n)
  have hint_shift : Integrable f_shift volume := by
    simpa [f_shift, sub_sub_cancel] using
      (integrable_posPartKernel hσ0 hσ1 hpn_inv (hΨc n) (hΨL n) (hΨM n) (z n)).comp_sub_left (z n)
  let g_dom : Rn N → ℝ := fun h ↦
    B ^ (p n - 1) * (B ^ (-k₀) * L ^ k₀ *
        (ball (0 : Rn N) r).indicator (fun z ↦ ‖z‖ ^ (1 - (N : ℝ) - σ)) h +
      (ball (0 : Rn N) R).indicator (fun _ ↦ (1 : ℝ) / r ^ ((N : ℝ) + σ)) h +
      (closedBall (0 : Rn N) (R / 2))ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ))) h)
  have hg_int : Integrable g_dom volume :=
    (((hi1.integrable_indicator measurableSet_ball).const_mul _).add
      ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball)
      |>.add (hi3.integrable_indicator measurableSet_closedBall.compl)).const_mul _
  have hf_le_g : ∀ h : Rn N, f_shift h ≤ g_dom h := by
    intro h
    have hnn1 : 0 ≤ B ^ (-k₀) * L ^ k₀ *
        (ball (0 : Rn N) r).indicator (fun z ↦ ‖z‖ ^ (1 - (N : ℝ) - σ)) h :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hL _))
        (Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) h)
    have hnn2 : 0 ≤ (ball (0 : Rn N) R).indicator (fun _ ↦ (1 : ℝ) / r ^ ((N : ℝ) + σ)) h :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) h
    have hnn3 : 0 ≤ (closedBall (0 : Rn N) (R / 2))ᶜ.indicator
        (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ))) h :=
      Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) h
    by_cases hh0 : h = 0
    · subst hh0
      simp only [f_shift, sub_zero, sub_self, max_self, Real.zero_rpow (by linarith : p n - 1 ≠ 0),
        zero_div]
      exact mul_nonneg (Real.rpow_nonneg hB.le _) (add_nonneg (add_nonneg hnn1 hnn2) hnn3)
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      rcases lt_or_ge ‖h‖ r with hlt_r | hge_r
      · have hmem : h ∈ ball (0 : Rn N) r := by rwa [mem_ball_zero_iff]
        have hlip : max (Ψ n (z n) - Ψ n (z n - h)) 0 ≤ L * ‖h‖ :=
          max_le ((le_abs_self _).trans (by simpa using hΨL n (z n) (z n - h))) (by positivity)
        have hLr : L * ‖h‖ ^ (1 - σ) ≤ B :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hlt_r.le (by linarith)) hL).trans
            hr_lip
        have hpow_eq : (L * ‖h‖) ^ (p n - 1) / ‖h‖ ^ ((N : ℝ) + σ * p n) =
            (L * ‖h‖ ^ (1 - σ)) ^ (p n - 1 - k₀) * L ^ k₀ * ‖h‖ ^ (1 - (N : ℝ) - σ) := by
          rw [Real.mul_rpow hL hpos.le, Real.mul_rpow hL (Real.rpow_nonneg hpos.le _),
            ← Real.rpow_mul hpos.le]
          rcases eq_or_lt_of_le hL with rfl | hLpos
          · simp [Real.zero_rpow (by linarith : p n - 1 ≠ 0), Real.zero_rpow hk₀.ne']
          · rw [mul_div_assoc, ← Real.rpow_sub hpos, mul_assoc (L ^ _ * _), mul_mul_mul_comm,
              ← Real.rpow_add hLpos, sub_add_cancel, ← Real.rpow_add hpos]
            congr 2; have hk1 : k₀ * (1 - σ) = 1 := one_div_mul_cancel (by linarith); nlinarith
        have hb1 : f_shift h ≤ B ^ (p n - 1) * (B ^ (-k₀) * L ^ k₀ * ‖h‖ ^ (1 - (N : ℝ) - σ)) :=
          calc f_shift h ≤ (L * ‖h‖) ^ (p n - 1) / ‖h‖ ^ ((N : ℝ) + σ * p n) :=
                div_le_div_of_nonneg_right
                  (Real.rpow_le_rpow (le_max_right _ _) hlip (by linarith))
                  (Real.rpow_nonneg hpos.le _)
            _ = (L * ‖h‖ ^ (1 - σ)) ^ (p n - 1 - k₀) * L ^ k₀ * ‖h‖ ^ (1 - (N : ℝ) - σ) := hpow_eq
            _ ≤ B ^ (p n - 1 - k₀) * L ^ k₀ * ‖h‖ ^ (1 - (N : ℝ) - σ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (by positivity) hLr (by linarith)) (Real.rpow_nonneg hL _))
                  (Real.rpow_nonneg hpos.le _)
            _ = B ^ (p n - 1) * (B ^ (-k₀) * L ^ k₀ * ‖h‖ ^ (1 - (N : ℝ) - σ)) := by
                rw [sub_eq_add_neg, Real.rpow_add hB]; ring
        refine hb1.trans ?_
        rw [← Set.indicator_of_mem hmem (fun z ↦ ‖z‖ ^ (1 - (N : ℝ) - σ))]
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right hnn2).trans (le_add_of_nonneg_right hnn3))
          (Real.rpow_nonneg hB.le _)
      · rcases lt_or_ge ‖h‖ R with hlt_R | hge_R
        · have hmem : h ∈ ball (0 : Rn N) R := by rwa [mem_ball_zero_iff]
          set y : Rn N := z n - h
          have hnorm_y : r / 2 ≤ ‖z₀ - y‖ := by
            have hz1 : ‖z n - z₀‖ < r / 2 := by simpa [dist_eq_norm] using mem_ball.mp hzn
            have htri : ‖h‖ ≤ ‖z n - z₀‖ + ‖z₀ - y‖ := by
              simpa [y] using norm_add_le (z n - z₀) (z₀ - y)
            linarith
          have hA_le : (φ z₀ - φ y) / ‖z₀ - y‖ ^ σ ≤ A := by
            dsimp [A]; rw [LInfPlusLiteral_def]
            exact le_csSup hbddA
              ⟨y, fun heq ↦ by rw [heq, sub_self, norm_zero] at hnorm_y; linarith, rfl⟩
          have hinv_diff : |1 / ‖h‖ ^ σ - 1 / ‖z₀ - y‖ ^ σ| ≤
              ‖z n - z₀‖ ^ σ / (r / 2) ^ (2 * σ) := by
            have h1 := Real.rpow_pos_of_pos hpos σ
            have h2 := Real.rpow_pos_of_pos (show 0 < ‖z₀ - y‖ by linarith) σ
            rw [show 1 / ‖h‖ ^ σ - 1 / ‖z₀ - y‖ ^ σ =
              (‖z₀ - y‖ ^ σ - ‖h‖ ^ σ) / (‖h‖ ^ σ * ‖z₀ - y‖ ^ σ) by field_simp,
              abs_div, abs_of_pos (mul_pos h1 h2)]
            have hdiff_n : |‖z₀ - y‖ - ‖h‖| ≤ ‖z n - z₀‖ := by
              have := abs_norm_sub_norm_le (z₀ - y) (z n - y)
              rwa [show z n - y = h by simp [y], show (z₀ - y) - h = z₀ - z n by dsimp [y]; abel,
                norm_sub_rev z₀ (z n)] at this
            have hden_ge : (r / 2) ^ (2 * σ) ≤ ‖h‖ ^ σ * ‖z₀ - y‖ ^ σ := by
              rw [show (r / 2) ^ (2 * σ) = (r / 2) ^ σ * (r / 2) ^ σ by
                rw [← Real.rpow_add (by positivity)]; ring_nf]
              exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hσ0.le)
                (Real.rpow_le_rpow (by positivity) hnorm_y hσ0.le) (by positivity) h1.le
            exact div_le_div₀ (Real.rpow_nonneg (norm_nonneg _) _)
              ((rpow_sub_abs_le hσ0 hσ1 (norm_nonneg _) (norm_nonneg _)).trans
                (Real.rpow_le_rpow (abs_nonneg _) hdiff_n hσ0.le))
              (Real.rpow_pos_of_pos (by positivity) _) hden_ge
          have hq_ub : (Ψ n (z n) - Ψ n y) / ‖h‖ ^ σ ≤ B := by
            have hterm : (Ψ n (z n) - Ψ n y) / ‖h‖ ^ σ - (φ z₀ - φ y) / ‖z₀ - y‖ ^ σ =
                ((Ψ n (z n) - φ (z n)) + (φ (z n) - φ z₀) + (φ y - Ψ n y)) / ‖h‖ ^ σ +
                  (φ z₀ - φ y) * (1 / ‖h‖ ^ σ - 1 / ‖z₀ - y‖ ^ σ) := by ring
            have hp1' : ((Ψ n (z n) - φ (z n)) + (φ (z n) - φ z₀) + (φ y - Ψ n y)) / ‖h‖ ^ σ ≤
                ε / 4 + |φ (z n) - φ z₀| / r ^ σ := by
              have hnum : (Ψ n (z n) - φ (z n)) + (φ (z n) - φ z₀) + (φ y - Ψ n y) ≤
                  (ε / 4) * r ^ σ + |φ (z n) - φ z₀| := by
                linarith [(abs_le.mp (hΨn (z n))).2, (abs_le.mp (hΨn y)).1,
                  le_abs_self (φ (z n) - φ z₀)]
              exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hpos.le _)).trans
                ((div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr σ)
                  (Real.rpow_le_rpow hr.le hge_r hσ0.le)).trans_eq
                  (by rw [add_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr σ).ne']))
            have hp2' : (φ z₀ - φ y) * (1 / ‖h‖ ^ σ - 1 / ‖z₀ - y‖ ^ σ) ≤
                2 * M * ‖z n - z₀‖ ^ σ / (r / 2) ^ (2 * σ) := by
              have hφ2M : |φ z₀ - φ y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hφM z₀, hφM y])
              exact (by rw [← abs_mul]; exact le_abs_self _ :
                (φ z₀ - φ y) * _ ≤ |φ z₀ - φ y| * _).trans
                ((mul_le_mul hφ2M hinv_diff (abs_nonneg _) (by linarith)).trans_eq (by ring))
            dsimp [B]; linarith
          have hmax_ub : max (Ψ n (z n) - Ψ n y) 0 ≤ B * ‖h‖ ^ σ :=
            max_le ((div_le_iff₀ (Real.rpow_pos_of_pos hpos σ)).mp hq_ub) (by positivity)
          have hb2 : f_shift h ≤ B ^ (p n - 1) * (1 / r ^ ((N : ℝ) + σ)) :=
            calc f_shift h ≤ (B * ‖h‖ ^ σ) ^ (p n - 1) / ‖h‖ ^ ((N : ℝ) + σ * p n) :=
                  div_le_div_of_nonneg_right
                    (Real.rpow_le_rpow (le_max_right _ _) hmax_ub (by linarith))
                    (Real.rpow_nonneg hpos.le _)
              _ = B ^ (p n - 1) / ‖h‖ ^ ((N : ℝ) + σ) := by
                  rw [Real.mul_rpow hB.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
                    mul_div_assoc, ← Real.rpow_sub hpos, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
                  congr 2; ring
              _ ≤ B ^ (p n - 1) * (1 / r ^ ((N : ℝ) + σ)) := by rw [mul_one_div]; gcongr
          refine hb2.trans ?_
          rw [← Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ) / r ^ ((N : ℝ) + σ))]
          exact mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_left hnn1).trans (le_add_of_nonneg_right hnn3))
            (Real.rpow_nonneg hB.le _)
        · have hmem : h ∈ (closedBall (0 : Rn N) (R / 2))ᶜ := by
            rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith
          have hmax_ub : max (Ψ n (z n) - Ψ n (z n - h)) 0 ≤ B * ‖h‖ ^ σ := by
            refine max_le ?_ (by positivity)
            have h2M : Ψ n (z n) - Ψ n (z n - h) ≤ 2 * M :=
              (le_abs_self _).trans ((abs_sub _ _).trans
                (by linarith [hΨM n (z n), hΨM n (z n - h)]))
            have hRpow : R ^ σ ≤ ‖h‖ ^ σ := Real.rpow_le_rpow (by linarith) hge_R hσ0.le
            have := (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) σ)).mp hR_bdd
            nlinarith
          have hb3 : f_shift h ≤ B ^ (p n - 1) * ‖h‖ ^ (-((N : ℝ) + σ)) :=
            (div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (le_max_right _ _) hmax_ub (by linarith))
              (Real.rpow_nonneg hpos.le _)).trans_eq (by
                rw [Real.mul_rpow hB.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
                  mul_div_assoc, ← Real.rpow_sub hpos]; congr 2; ring)
          refine hb3.trans ?_
          rw [← Set.indicator_of_mem hmem (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ)))]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hnn1 hnn2))
            (Real.rpow_nonneg hB.le _)
  have hint_ub : 2 * ∫ y : Rn N, (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) /
        ‖z n - y‖ ^ ((N : ℝ) + σ * p n) ≤ B ^ (p n - 1) * Ctot := by
    have hshift_eq : ∫ y : Rn N, (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) /
          ‖z n - y‖ ^ ((N : ℝ) + σ * p n) = ∫ h : Rn N, f_shift h := by
      simpa [f_shift, sub_sub_cancel] using
        MeasureTheory.integral_sub_left_eq_self f_shift volume (z n)
    rw [hshift_eq]
    have hg_eval : ∫ h : Rn N, g_dom h = B ^ (p n - 1) * (C1 + C2 + C3) := by
      have hf1 : Integrable (fun h : Rn N ↦ B ^ (-k₀) * L ^ k₀ *
          (ball (0 : Rn N) r).indicator (fun z ↦ ‖z‖ ^ (1 - (N : ℝ) - σ)) h) volume :=
        (hi1.integrable_indicator measurableSet_ball).const_mul _
      have hf2 : Integrable (fun h : Rn N ↦
          (ball (0 : Rn N) R).indicator (fun _ ↦ 1 / r ^ ((N : ℝ) + σ)) h) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
      have hf3 : Integrable (fun h : Rn N ↦
          (closedBall (0 : Rn N) (R / 2))ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ))) h) volume :=
        hi3.integrable_indicator measurableSet_closedBall.compl
      have h12 : Integrable (fun h : Rn N ↦
          B ^ (-k₀) * L ^ k₀ * (ball (0 : Rn N) r).indicator (fun z ↦ ‖z‖ ^ (1 - (N : ℝ) - σ)) h +
            (ball (0 : Rn N) R).indicator (fun _ ↦ 1 / r ^ ((N : ℝ) + σ)) h) volume := hf1.add hf2
      dsimp [g_dom]
      rw [integral_const_mul, integral_add h12 hf3, integral_add hf1 hf2,
        integral_const_mul, integral_indicator measurableSet_ball,
        integral_indicator measurableSet_ball, integral_indicator measurableSet_closedBall.compl,
        setIntegral_const, smul_eq_mul]
      dsimp [C1, C2, C3]; ring
    have hmono := integral_mono hint_shift hg_int hf_le_g
    calc 2 * ∫ h : Rn N, f_shift h ≤ B ^ (p n - 1) * (2 * (C1 + C2 + C3)) := by linarith
      _ ≤ B ^ (p n - 1) * Ctot :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hB.le _)
  refine lt_of_le_of_lt ?_ hCtotn; rw [posPartInt_apply]
  have hnn : 0 ≤ 2 * ∫ y : Rn N, (max (Ψ n (z n) - Ψ n y) 0) ^ (p n - 1) /
      ‖z n - y‖ ^ ((N : ℝ) + σ * p n) :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h1 := Real.rpow_le_rpow hnn hint_ub (by positivity : 0 ≤ 1 / (p n - 1))
  rwa [Real.mul_rpow (Real.rpow_nonneg hB.le _) hCtot.le, ← Real.rpow_mul hB.le,
    mul_one_div_cancel (by linarith : p n - 1 ≠ 0), Real.rpow_one] at h1

/-- Asymptotic limit of the positive integral part as $p_n \to \infty$, $z_n \to z_0$, and
$\Psi_n \to \varphi$ uniformly with uniform Lipschitz and sup bounds. -/
theorem tendsto_posPartInt [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {z : ℕ → Rn N} {z₀ : Rn N} (hz : Tendsto z atTop (𝓝 z₀))
    {Ψ : ℕ → Rn N → ℝ} {φ : Rn N → ℝ} {L M : ℝ}
    (hΨc : ∀ n, Continuous (Ψ n))
    (hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖)
    (hΨM : ∀ n x, |Ψ n x| ≤ M)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φ x| ≤ ε) :
    Tendsto (fun n ↦ posPartInt σ (p n) (Ψ n) (z n)) atTop (𝓝 (-LInfMinus σ φ z₀)) := by
  have hL := nonneg_of_lip (hΨL 0)
  have hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖ := fun x y ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨n, hn⟩ := (hunif (ε / 2) (half_pos hε)).exists
      have h1 := abs_add_le (φ x - Ψ n x) (Ψ n x - Ψ n y)
      have h2 := abs_add_le ((φ x - Ψ n x) + (Ψ n x - Ψ n y)) (Ψ n y - φ y)
      have hx := hn x; rw [abs_sub_comm] at hx
      rw [show (φ x - Ψ n x) + (Ψ n x - Ψ n y) + (Ψ n y - φ y) = φ x - φ y by ring] at h2
      linarith [hΨL n x y, hn y]
  have hφM : ∀ x, |φ x| ≤ M := fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨n, hn⟩ := (hunif ε hε).exists
    have h1 := abs_add_le (φ x - Ψ n x) (Ψ n x)
    rw [sub_add_cancel, abs_sub_comm] at h1; linarith [hn x, hΨM n x]
  have hφc : Continuous φ := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (L + 1), by positivity, fun y hy ↦ by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      have h1 : L * ‖y - x‖ < (L + 1) * (ε / (L + 1)) := by nlinarith [norm_nonneg (y - x)]
      exact (hφL y x).trans_lt (h1.trans_eq (mul_div_cancel₀ ε (by linarith)))⟩
  rw [LInfMinus_eq_neg_LInfPlusLiteral, neg_neg, Metric.tendsto_atTop]
  intro ε hε
  have hlow := tendsto_posPartInt_lower hσ0 hσ1 hp hz hΨc hΨL hΨM hφc hunif hε
  have hup := tendsto_posPartInt_upper hσ0 hσ1 hp hz hΨc hΨL hΨM hφc hφL hφM hunif hε
  obtain ⟨N₀, hN₀⟩ := (hlow.and hup).exists_forall_of_atTop
  exact ⟨N₀, fun n hn ↦ by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(hN₀ n hn).2], by linarith [(hN₀ n hn).1]⟩⟩

/-- Asymptotic limit of the negative integral part as $p_n \to \infty$, $z_n \to z_0$, and
$\Psi_n \to \varphi$ uniformly with uniform Lipschitz and sup bounds. -/
theorem tendsto_negPartInt [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {z : ℕ → Rn N} {z₀ : Rn N} (hz : Tendsto z atTop (𝓝 z₀))
    {Ψ : ℕ → Rn N → ℝ} {φ : Rn N → ℝ} {L M : ℝ}
    (hΨc : ∀ n, Continuous (Ψ n))
    (hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖)
    (hΨM : ∀ n x, |Ψ n x| ≤ M)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φ x| ≤ ε) :
    Tendsto (fun n ↦ negPartInt σ (p n) (Ψ n) (z n)) atTop (𝓝 (LInfPlus σ φ z₀)) := by
  have h := tendsto_posPartInt hσ0 hσ1 hp hz (Ψ := fun n ↦ -Ψ n) (φ := -φ) (L := L) (M := M)
    (fun n ↦ (hΨc n).neg)
    (fun n x y ↦ by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hΨL n x y)
    (fun n x ↦ by simpa using hΨM n x)
    (fun ε hε ↦ (hunif ε hε).mono fun n hn x ↦ by
      simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hn x)
  have heq : (fun n ↦ posPartInt σ (p n) (-Ψ n) (z n)) =
      (fun n ↦ negPartInt σ (p n) (Ψ n) (z n)) := by
    ext n; rw [posPartInt_apply, negPartInt_apply]
    congr 3; ext y; simp only [Pi.neg_apply]; ring_nf
  have hlim : -LInfMinus σ (-φ) z₀ = LInfPlus σ φ z₀ := by
    rw [LInfMinus_eq_neg_LInfPlusLiteral, neg_neg, LInfPlusLiteral_def, LInfPlus_def]
    congr 1; ext r; simp only [mem_image, Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> (rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ring⟩)
  rwa [heq, hlim] at h

/-! ### Viscosity Limit Stability Theorems -/

private theorem exists_touching_below_seq [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {u : ℕ → Rn N → ℝ} {uInf : Rn N → ℝ} (huInf : MemC0 Ω uInf)
    (huC0 : ∀ᶠ n in atTop, MemC0 Ω (u n))
    (hunif : Tendsto (fun n ↦ sSup (Set.range fun x ↦ |u n x - uInf x|)) atTop (𝓝 0))
    {z₀ : Rn N} (hz₀ : z₀ ∈ U) {φ : Rn N → ℝ} (hφ : IsC01 φ)
    (hφz : φ z₀ = uInf z₀) (hφle : ∀ x, φ x ≤ uInf x)
    (χ : ContDiffBump (0 : Rn N)) (hχ_one : ∀ x ∈ closure Ω, χ x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    let φε : Rn N → ℝ := fun x ↦ φ x - ε * χ x * ‖x - z₀‖ ^ 2
    ∃ (z : ℕ → Rn N) (Ψ : ℕ → Rn N → ℝ) (L M : ℝ),
      Tendsto z atTop (𝓝 z₀) ∧
      (∀ᶠ n in atTop, z n ∈ U ∧ IsC01 (Ψ n) ∧ Ψ n (z n) = u n (z n) ∧ ∀ x, Ψ n x ≤ u n x) ∧
      (∀ n, Continuous (Ψ n)) ∧
      (∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖) ∧
      (∀ n x, |Ψ n x| ≤ M) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φε x| ≤ δ) := by
  classical
  intro φε
  have hφε_C01 : IsC01 φε := (isC01_iff φε).mpr
    ⟨((isC01_iff φ).mp hφ).1.sub ((contDiff_const.mul (χ.contDiff (n := 1))).mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)),
      ((isC01_iff φ).mp hφ).2.sub (χ.hasCompactSupport.mul_left.mul_right)⟩
  have hφε_c : Continuous φε := ((isC01_iff φε).mp hφε_C01).1.continuous
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  let η : ContDiffBump z₀ := ⟨rU / 4, rU / 2, by positivity, by linarith⟩
  have hη_C01 : IsC01 (fun x ↦ η x) := (isC01_iff _).mpr ⟨η.contDiff, η.hasCompactSupport⟩
  have hχ_C01 : IsC01 (fun x ↦ χ x) := (isC01_iff _).mpr ⟨χ.contDiff, χ.hasCompactSupport⟩
  have hη_supp : ∀ x, x ∉ U → η x = 0 := fun x hx ↦
    η.zero_of_le_dist (by
      by_contra hlt; push Not at hlt
      exact hx (hballU (lt_trans hlt (show η.rOut < rU by dsimp [η]; linarith))))
  have hunif_pt : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |u n x - uInf x| ≤ δ := fun δ hδ ↦ by
    filter_upwards [huC0, hunif.eventually (gt_mem_nhds hδ)] with n hun hsup x
    have hbdd : BddAbove (Set.range fun y ↦ |u n y - uInf y|) := by
      have hdiff0 : MemC0 Ω (fun y ↦ u n y - uInf y) := (memC0_iff Ω _).mpr
        ⟨((memC0_iff Ω _).mp hun).1.sub ((memC0_iff Ω _).mp huInf).1,
          fun y hy ↦ by simp [((memC0_iff Ω _).mp hun).2 y hy, ((memC0_iff Ω _).mp huInf).2 y hy]⟩
      obtain ⟨C, hC⟩ := (hasCompactSupport_of_memC0 hΩb hdiff0).exists_bound_of_continuous
        ((memC0_iff Ω _).mp hdiff0).1
      exact ⟨C, by rintro _ ⟨y, rfl⟩; simpa [Real.norm_eq_abs] using hC y⟩
    exact (le_csSup hbdd ⟨x, rfl⟩).trans hsup.le
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hex_min : ∀ n, ∃ w ∈ closure Ω,
      IsMinOn (fun x ↦ if MemC0 Ω (u n) then u n x - φε x else 0) (closure Ω) w := fun n ↦ by
    by_cases hn : MemC0 Ω (u n)
    · obtain ⟨w, hwK, hwMin⟩ := hK.exists_isMinOn ⟨z₀, subset_closure (hUΩ hz₀)⟩
        ((((memC0_iff Ω _).mp hn).1.sub hφε_c).continuousOn)
      exact ⟨w, hwK, fun x hx ↦ by simp only [hn, ↓reduceIte]; exact hwMin hx⟩
    · exact ⟨z₀, subset_closure (hUΩ hz₀), fun x _ ↦ by simp only [hn, ↓reduceIte]; exact le_rfl⟩
  choose z hzK hzMin using hex_min
  let m : ℕ → ℝ := fun n ↦ u n (z n) - φε (z n)
  have hm_tend : Tendsto m atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
    obtain ⟨N₀, hN₀⟩ := (huC0.and (hunif_pt (δ / 2) (half_pos hδ))).exists_forall_of_atTop
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hun, hpt⟩ := hN₀ n hn
    have hmin_n : ∀ x ∈ closure Ω, m n ≤ u n x - φε x := fun x hx ↦ by
      have := hzMin n hx; simp only [hun, ↓reduceIte] at this; exact this
    have hm_ub : m n ≤ δ / 2 := by
      have h1 := hmin_n z₀ (subset_closure (hUΩ hz₀))
      rw [show φε z₀ = uInf z₀ by simp [φε, hφz]] at h1
      exact h1.trans ((le_abs_self _).trans (hpt z₀))
    have hm_lb : -(δ / 2) ≤ m n := by
      have h1 : φε (z n) ≤ uInf (z n) := by
        dsimp [φε]
        linarith [hφle (z n),
          mul_nonneg (mul_nonneg hε.le (χ.nonneg' (z n))) (sq_nonneg ‖z n - z₀‖)]
      dsimp [m]; linarith [(abs_le.mp (hpt (z n))).1]
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hz_tend : Tendsto z atTop (𝓝 z₀) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
    let S : Set (Rn N) := closure Ω \ ball z₀ δ
    rcases S.eq_empty_or_nonempty with hSempty | hSne
    · refine ⟨0, fun n _ ↦ ?_⟩
      by_contra hnot
      have hmem : z n ∈ S := ⟨hzK n, by simpa [mem_ball] using hnot⟩
      rw [hSempty] at hmem; exact hmem
    · obtain ⟨w₀, hw₀S, hw₀min⟩ := (hK.diff isOpen_ball).exists_isMinOn hSne
        (((memC0_iff Ω _).mp huInf).1.sub hφε_c).continuousOn
      set cδ : ℝ := uInf w₀ - φε w₀
      have hcδ : 0 < cδ := by
        have hw₀ne : w₀ ≠ z₀ := fun h ↦ hw₀S.2 (by simp [h, hδ])
        have hpos : 0 < ‖w₀ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₀ne)
        dsimp [cδ, φε]; rw [hχ_one w₀ hw₀S.1]; nlinarith [hφle w₀, sq_pos_of_pos hpos]
      obtain ⟨N₀, hN₀⟩ := (huC0.and ((hunif_pt (cδ / 3) (by positivity)).and
        (hm_tend.eventually
          (gt_mem_nhds (show (0 : ℝ) < cδ / 3 by positivity))))).exists_forall_of_atTop
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨_, hpt, hmn⟩ := hN₀ n hn
      by_contra hnot
      have hge : cδ ≤ uInf (z n) - φε (z n) := hw₀min ⟨hzK n, by simpa [mem_ball] using hnot⟩
      dsimp [m] at hmn; linarith [(abs_le.mp (hpt (z n))).1, hge]
  let Ψ : ℕ → Rn N → ℝ := fun n x ↦
    if |m n| ≤ 1 then if 0 ≤ m n then φε x + m n * η x else φε x + m n * χ x else φε x
  obtain ⟨Lφ, Mφ, hLφ, hMφ⟩ := isC01_exists_lip_bound hφε_C01
  obtain ⟨Lη, _, hLη, _⟩ := isC01_exists_lip_bound hη_C01
  obtain ⟨Lχ, _, hLχ, _⟩ := isC01_exists_lip_bound hχ_C01
  refine ⟨z, Ψ, Lφ + max Lη Lχ, Mφ + 1, hz_tend, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [huC0,
      hz_tend.eventually (Metric.ball_mem_nhds z₀ (show 0 < η.rIn by dsimp [η]; positivity)),
      hm_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hun hzn_in hmn_lt
    have hmn1 : |m n| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp hmn_lt).le
    have hmin_n : ∀ x ∈ closure Ω, m n ≤ u n x - φε x := fun x hx ↦ by
      have := hzMin n hx; simp only [hun, ↓reduceIte] at this; exact this
    refine ⟨hballU (lt_trans (mem_ball.mp hzn_in) (by dsimp [η]; linarith)), ?_, ?_, ?_⟩
    · dsimp [Ψ]; simp only [hmn1, ↓reduceIte]; split_ifs
      · exact (isC01_iff _).mpr
          ⟨((isC01_iff _).mp hφε_C01).1.add (contDiff_const.mul ((isC01_iff _).mp hη_C01).1),
          ((isC01_iff _).mp hφε_C01).2.add ((isC01_iff _).mp hη_C01).2.mul_left⟩
      · exact (isC01_iff _).mpr
          ⟨((isC01_iff _).mp hφε_C01).1.add (contDiff_const.mul ((isC01_iff _).mp hχ_C01).1),
          ((isC01_iff _).mp hφε_C01).2.add ((isC01_iff _).mp hχ_C01).2.mul_left⟩
    · dsimp [Ψ]; simp only [hmn1, ↓reduceIte]; split_ifs
      · rw [η.one_of_mem_closedBall (ball_subset_closedBall hzn_in), mul_one]; dsimp [m]; ring
      · rw [hχ_one (z n) (hzK n), mul_one]; dsimp [m]; ring
    · intro x; dsimp [Ψ]; simp only [hmn1, ↓reduceIte]; split_ifs with hm0
      · by_cases hxK : x ∈ closure Ω
        · linarith [hmin_n x hxK, mul_le_of_le_one_right hm0 (η.le_one (x := x))]
        · have hxΩ : x ∉ Ω := fun h ↦ hxK (subset_closure h)
          rw [hη_supp x (fun h ↦ hxΩ (hUΩ h)), mul_zero, add_zero,
            ((memC0_iff Ω _).mp hun).2 x hxΩ]
          have hInf0 := ((memC0_iff Ω _).mp huInf).2 x hxΩ
          dsimp [φε]
          linarith [hφle x, mul_nonneg (mul_nonneg hε.le (χ.nonneg' x)) (sq_nonneg ‖x - z₀‖)]
      · push Not at hm0
        by_cases hxK : x ∈ closure Ω
        · rw [hχ_one x hxK, mul_one]; linarith [hmin_n x hxK]
        · have hxΩ : x ∉ Ω := fun h ↦ hxK (subset_closure h)
          rw [((memC0_iff Ω _).mp hun).2 x hxΩ]
          have hInf0 := ((memC0_iff Ω _).mp huInf).2 x hxΩ
          dsimp [φε]
          linarith [hφle x, mul_nonpos_of_nonpos_of_nonneg hm0.le (χ.nonneg' x),
            mul_nonneg (mul_nonneg hε.le (χ.nonneg' x)) (sq_nonneg ‖x - z₀‖)]
  · intro n; dsimp [Ψ]; split_ifs
    · exact hφε_c.add (continuous_const.mul η.continuous)
    · exact hφε_c.add (continuous_const.mul χ.continuous)
    · exact hφε_c
  · intro n x y; dsimp [Ψ]; split_ifs with h1 _
    · calc |(φε x + m n * η x) - (φε y + m n * η y)|
          = |(φε x - φε y) + m n * (η x - η y)| := by ring_nf
        _ ≤ |φε x - φε y| + |m n| * |η x - η y| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Lφ * ‖x - y‖ + 1 * (Lη * ‖x - y‖) := by
          gcongr
          · exact hLφ x y
          · exact hLη x y
        _ ≤ (Lφ + max Lη Lχ) * ‖x - y‖ := by nlinarith [le_max_left Lη Lχ, norm_nonneg (x - y)]
    · calc |(φε x + m n * χ x) - (φε y + m n * χ y)|
          = |(φε x - φε y) + m n * (χ x - χ y)| := by ring_nf
        _ ≤ |φε x - φε y| + |m n| * |χ x - χ y| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Lφ * ‖x - y‖ + 1 * (Lχ * ‖x - y‖) := by
          gcongr
          · exact hLφ x y
          · exact hLχ x y
        _ ≤ (Lφ + max Lη Lχ) * ‖x - y‖ := by nlinarith [le_max_right Lη Lχ, norm_nonneg (x - y)]
    · exact (hLφ x y).trans (mul_le_mul_of_nonneg_right
        (by linarith [nonneg_of_lip hLη, le_max_left Lη Lχ]) (norm_nonneg _))
  · intro n x; dsimp [Ψ]; split_ifs with h1 _
    · calc |φε x + m n * η x| ≤ |φε x| + |m n| * |η x| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Mφ + 1 * 1 := by
          gcongr
          · exact hMφ x
          · rw [abs_of_nonneg (η.nonneg' x)]; exact η.le_one
        _ = Mφ + 1 := by ring
    · calc |φε x + m n * χ x| ≤ |φε x| + |m n| * |χ x| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Mφ + 1 * 1 := by
          gcongr
          · exact hMφ x
          · rw [abs_of_nonneg (χ.nonneg' x)]; exact χ.le_one
        _ = Mφ + 1 := by ring
    · linarith [hMφ x]
  · intro δ hδ
    filter_upwards [hm_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ one_pos))]
      with n hn x
    have hmn : |m n| < min δ 1 := by simpa [Real.dist_eq] using mem_ball.mp hn
    dsimp [Ψ]; simp only [(hmn.trans_le (min_le_right _ _)).le, ↓reduceIte]; split_ifs
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (η.nonneg' x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) η.le_one).trans
        (hmn.trans_le (min_le_left _ _)).le
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (χ.nonneg' x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans
        (hmn.trans_le (min_le_left _ _)).le

private theorem LInf_perturbation_bound [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {φ : Rn N → ℝ} (hφ : IsC01 φ) (z₀ : Rn N) (χ : ContDiffBump (0 : Rn N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ,
      let φε : Rn N → ℝ := fun x ↦ φ x + ε * χ x * ‖x - z₀‖ ^ 2
      |LInfPlus σ φε z₀ - LInfPlus σ φ z₀| ≤ |ε| * C ∧
      |LInfMinus σ φε z₀ - LInfMinus σ φ z₀| ≤ |ε| * C := by
  obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφ
  set R : ℝ := χ.rOut + ‖z₀‖ + 1
  have hR : 0 < R := by linarith [χ.rOut_pos, norm_nonneg z₀]
  refine ⟨R ^ (2 - σ), Real.rpow_nonneg hR.le _, fun ε ↦ ?_⟩
  intro φε
  have hpt : ∀ y : Rn N, y ≠ z₀ →
      |(φε y - φε z₀) / ‖z₀ - y‖ ^ σ - (φ y - φ z₀) / ‖z₀ - y‖ ^ σ| ≤ |ε| * R ^ (2 - σ) := by
    intro y hy
    have hpos : 0 < ‖z₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hdiff : (φε y - φε z₀) / ‖z₀ - y‖ ^ σ - (φ y - φ z₀) / ‖z₀ - y‖ ^ σ =
        ε * χ y * ‖y - z₀‖ ^ 2 / ‖z₀ - y‖ ^ σ := by dsimp [φε]; simp [sub_self]; ring
    rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg (χ.nonneg' y),
      abs_of_nonneg (sq_nonneg ‖y - z₀‖), abs_of_pos (Real.rpow_pos_of_pos hpos _),
      norm_sub_rev y z₀]
    by_cases hχ0 : χ y = 0
    · rw [hχ0, mul_zero, zero_mul, zero_div]; positivity
    · have hy_ball : ‖y‖ < χ.rOut := by
        by_contra hge; push Not at hge
        exact hχ0 (χ.zero_of_le_dist (by simpa [dist_eq_norm] using hge))
      have hny : ‖z₀ - y‖ ≤ R := (norm_sub_le _ _).trans (by dsimp [R]; linarith)
      have hpow : ‖z₀ - y‖ ^ 2 / ‖z₀ - y‖ ^ σ = ‖z₀ - y‖ ^ (2 - σ) := by
        rw [← Real.rpow_natCast ‖z₀ - y‖ 2, ← Real.rpow_sub hpos]; norm_num
      rw [mul_div_assoc, hpow]
      calc |ε| * χ y * ‖z₀ - y‖ ^ (2 - σ) ≤ |ε| * 1 * R ^ (2 - σ) := by
            gcongr
            · exact χ.le_one
            · linarith
        _ = |ε| * R ^ (2 - σ) := by ring
  have hφε_C01 : IsC01 φε := (isC01_iff φε).mpr
    ⟨((isC01_iff φ).mp hφ).1.add ((contDiff_const.mul (χ.contDiff (n := 1))).mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)),
      ((isC01_iff φ).mp hφ).2.add (χ.hasCompactSupport.mul_left.mul_right)⟩
  obtain ⟨Lε, Mε, hLε, hMε⟩ := isC01_exists_lip_bound hφε_C01
  have hne : ({y : Rn N | y ≠ z₀}).Nonempty := by
    obtain ⟨e, he⟩ := exists_unit_vec (N := N)
    refine ⟨z₀ + e, fun h ↦ ?_⟩
    have h0 : ‖e‖ = 0 := by rw [show e = 0 by simpa using h, norm_zero]
    linarith
  have hbdd_up : ∀ (g : Rn N → ℝ) (Lg Mg : ℝ), (∀ x y, |g x - g y| ≤ Lg * ‖x - y‖) →
      (∀ x, |g x| ≤ Mg) → BddAbove ((fun y ↦ (g y - g z₀) / ‖z₀ - y‖ ^ σ) '' {y | y ≠ z₀}) := by
    intro g Lg Mg hLg hMg
    have h := bddAbove_holderQuot_of_lip_bdd hσ0 hσ1 (φ := -g)
      (fun a b ↦ by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hLg a b)
      (fun a ↦ by simpa using hMg a) z₀
    convert h using 1; ext r; simp only [mem_image, Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> (rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ring⟩)
  have hbdd_lo : ∀ (g : Rn N → ℝ) (Lg Mg : ℝ), (∀ x y, |g x - g y| ≤ Lg * ‖x - y‖) →
      (∀ x, |g x| ≤ Mg) → BddBelow ((fun y ↦ (g y - g z₀) / ‖z₀ - y‖ ^ σ) '' {y | y ≠ z₀}) := by
    intro g Lg Mg hLg hMg
    obtain ⟨B, hB⟩ := bddAbove_holderQuot_of_lip_bdd hσ0 hσ1 hLg hMg z₀
    refine ⟨-B, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    have h := hB ⟨y, hy, rfl⟩
    have : -((g z₀ - g y) / ‖z₀ - y‖ ^ σ) = (g y - g z₀) / ‖z₀ - y‖ ^ σ := by ring
    linarith
  have hbp := hbdd_up φ L M hφL hφM; have hbpε := hbdd_up φε Lε Mε hLε hMε
  have hbm := hbdd_lo φ L M hφL hφM; have hbmε := hbdd_lo φε Lε Mε hLε hMε
  constructor
  · rw [LInfPlus_def, LInfPlus_def, abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_),
      sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_)⟩
    · rintro _ ⟨y, hy, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpt y hy)).1, le_csSup hbp ⟨y, hy, rfl⟩]
    · rintro _ ⟨y, hy, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpt y hy)).2, le_csSup hbpε ⟨y, hy, rfl⟩]
  · rw [LInfMinus_def, LInfMinus_def, abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpt y hy)).1, csInf_le hbmε ⟨y, hy, rfl⟩]
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpt y hy)).2, csInf_le hbm ⟨y, hy, rfl⟩]

/-- Viscosity stability as $p_n \to \infty$ for the eigenvalue equation
$L_{\sigma,p_n} u_n = -c_n$, yielding a viscosity solution of
$\max\{L_{\sigma,\infty} u_\infty, L_{\sigma,\infty}^- u_\infty + c_\infty\} = 0$ in $U$. -/
theorem visc_limit_eigenvalue [NeZero N] (_hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {pseq : ℕ → ℝ} (hp : Tendsto pseq atTop atTop)
    {u : ℕ → Rn N → ℝ} {uInf : Rn N → ℝ} (huInf : MemC0 Ω uInf)
    (hunif : Tendsto (fun n ↦ sSup (Set.range fun x ↦ |u n x - uInf x|)) atTop (𝓝 0))
    {c : ℕ → Rn N → ℝ} {cInf : Rn N → ℝ}
    (hc_nonneg : ∀ᶠ n in atTop, ∀ x ∈ U, 0 ≤ c n x)
    (_hcInf_nonneg : ∀ x ∈ U, 0 ≤ cInf x)
    (_hcInf_cont : ContinuousOn cInf U)
    (hc_lim : ∀ (z : ℕ → Rn N) (z₀ : Rn N), z₀ ∈ U → Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n ↦ (c n (z n)) ^ (1 / (pseq n - 1))) atTop (𝓝 (cInf z₀)))
    (hsol : ∀ᶠ n in atTop, IsViscSol Ω U (LSp σ (pseq n)) (fun x ↦ -c n x) (u n)) :
    IsViscSol Ω U (fun φ x ↦ max (LInf σ φ x) (LInfMinus σ φ x + cInf x)) (fun _ ↦ 0) uInf := by
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : Rn N)
  set R : ℝ := max R₀ 1
  let χ : ContDiffBump (0 : Rn N) :=
    ⟨R, R + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  have hχ_one : ∀ x ∈ closure Ω, χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (closure_minimal
      (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))) isClosed_closedBall hx)
  have huC0 : ∀ᶠ n in atTop, MemC0 Ω (u n) := hsol.mono fun n hn ↦ by
    rw [isViscSol_iff, isViscSupersol_def] at hn; exact hn.1.1
  rw [isViscSol_iff]
  constructor
  · rw [isViscSupersol_def]
    refine ⟨huInf, fun z₀ hz₀ φ hφ hφz hφle ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := LInf_perturbation_bound hσ0 hσ1 hφ z₀ χ
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (2 * (C + 1)); have hε : 0 < ε := by positivity
    let φε : Rn N → ℝ := fun x ↦ φ x - ε * χ x * ‖x - z₀‖ ^ 2
    obtain ⟨z, Ψ, L, M, hz, htouch, hΨc, hΨL, hΨM, hΨu⟩ :=
      exists_touching_below_seq hΩb hUo hUΩ huInf huC0 hunif hz₀ hφ hφz hφle χ hχ_one hε
    have hP := tendsto_posPartInt hσ0 hσ1 hp hz hΨc hΨL hΨM hΨu
    have hQ := tendsto_negPartInt hσ0 hσ1 hp hz hΨc hΨL hΨM hΨu
    have hclim := hc_lim z z₀ hz₀ hz
    have hineq : ∀ᶠ n in atTop,
        negPartInt σ (pseq n) (Ψ n) (z n) ≤ posPartInt σ (pseq n) (Ψ n) (z n) ∧
        (c n (z n)) ^ (1 / (pseq n - 1)) ≤ posPartInt σ (pseq n) (Ψ n) (z n) := by
      filter_upwards [hsol, htouch, hc_nonneg, hp.eventually (eventually_gt_atTop (1 / (1 - σ)))]
        with n hsoln ⟨hznU, hΨC01, hΨeq, hΨle⟩ hcn hpn
      have hpn1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hpn
      have hvisc : LSp σ (pseq n) (Ψ n) (z n) ≤ -c n (z n) := by
        rw [isViscSol_iff, isViscSupersol_def] at hsoln
        exact hsoln.1.2 (z n) hznU (Ψ n) hΨC01 hΨeq hΨle
      rw [LSp_apply, fracPLapPointwise_eq_posPartInt_sub_negPartInt hσ0 hσ1 hpn (hΨc n)
        (hΨL n) (hΨM n) (z n)] at hvisc
      set Pn := posPartInt σ (pseq n) (Ψ n) (z n); set Qn := negPartInt σ (pseq n) (Ψ n) (z n)
      have hPn0 := posPartInt_nonneg σ (pseq n) (Ψ n) (z n)
      have hQn0 := negPartInt_nonneg σ (pseq n) (Ψ n) (z n)
      have hcn0 := hcn (z n) hznU
      constructor
      · have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hQn0 _)
          (by linarith : Qn ^ (pseq n - 1) ≤ Pn ^ (pseq n - 1))
          (by positivity : 0 ≤ 1 / (pseq n - 1))
        rwa [← Real.rpow_mul hQn0, ← Real.rpow_mul hPn0,
          mul_one_div_cancel (by linarith : pseq n - 1 ≠ 0), Real.rpow_one, Real.rpow_one] at h2
      · have h2 := Real.rpow_le_rpow hcn0
          (by linarith [Real.rpow_nonneg hQn0 (pseq n - 1)] : c n (z n) ≤ Pn ^ (pseq n - 1))
          (by positivity : 0 ≤ 1 / (pseq n - 1))
        rwa [← Real.rpow_mul hPn0, mul_one_div_cancel (by linarith : pseq n - 1 ≠ 0),
          Real.rpow_one] at h2
    have hlim1 := le_of_tendsto_of_tendsto hQ hP (hineq.mono fun _ h ↦ h.1)
    have hlim2 := le_of_tendsto_of_tendsto hclim hP (hineq.mono fun _ h ↦ h.2)
    have hpert := hC (-ε)
    rw [show (fun x ↦ φ x + -ε * χ x * ‖x - z₀‖ ^ 2) = φε by ext x; dsimp [φε]; ring,
      abs_neg, abs_of_pos hε] at hpert
    have hεC : ε * C ≤ δ / 2 := by
      have : ε * C = (δ / 2) * (C / (C + 1)) := by dsimp [ε]; field_simp
      rw [this]; exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    rw [LInf_def]
    exact max_le (by linarith [(abs_sub_le_iff.mp hpert.1).2, (abs_sub_le_iff.mp hpert.2).2])
      (by linarith [(abs_sub_le_iff.mp hpert.2).2])
  · rw [isViscSubsol_def]
    refine ⟨huInf, fun z₀ hz₀ φ hφ hφz hφge ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := LInf_perturbation_bound hσ0 hσ1 hφ z₀ χ
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (2 * (C + 1)); have hε : 0 < ε := by positivity
    let φε : Rn N → ℝ := fun x ↦ φ x + ε * χ x * ‖x - z₀‖ ^ 2
    have huInf_neg : MemC0 Ω (-uInf) := (memC0_iff Ω _).mpr
      ⟨((memC0_iff Ω _).mp huInf).1.neg, fun x hx ↦ by simp [((memC0_iff Ω _).mp huInf).2 x hx]⟩
    have huC0_neg : ∀ᶠ n in atTop, MemC0 Ω (-u n) := huC0.mono fun n hn ↦ (memC0_iff Ω _).mpr
      ⟨((memC0_iff Ω _).mp hn).1.neg, fun x hx ↦ by simp [((memC0_iff Ω _).mp hn).2 x hx]⟩
    have hunif_neg : Tendsto (fun n ↦ sSup (Set.range fun x ↦ |(-u n) x - (-uInf) x|))
        atTop (𝓝 0) := by
      refine hunif.congr fun n ↦ ?_; congr 1; ext r; simp only [mem_range, Pi.neg_apply]
      constructor <;> (rintro ⟨x, rfl⟩; exact ⟨x, by rw [neg_sub_neg, abs_sub_comm]⟩)
    have hφ_neg : IsC01 (-φ) := (isC01_iff _).mpr
      ⟨((isC01_iff _).mp hφ).1.neg, ((isC01_iff _).mp hφ).2.neg⟩
    obtain ⟨z, Ψ', L, M, hz, htouch', hΨ'c, hΨ'L, hΨ'M, hΨ'u⟩ :=
      exists_touching_below_seq hΩb hUo hUΩ huInf_neg huC0_neg hunif_neg hz₀ hφ_neg
        (by simp [hφz]) (fun x ↦ neg_le_neg (hφge x)) χ hχ_one hε
    let Ψ : ℕ → Rn N → ℝ := fun n x ↦ -Ψ' n x
    have hΨc : ∀ n, Continuous (Ψ n) := fun n ↦ (hΨ'c n).neg
    have hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ L * ‖x - y‖ := fun n x y ↦ by
      dsimp [Ψ]; rw [neg_sub_neg, abs_sub_comm]; exact hΨ'L n x y
    have hΨM : ∀ n x, |Ψ n x| ≤ M := fun n x ↦ by simpa [Ψ] using hΨ'M n x
    have hΨu : ∀ η > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φε x| ≤ η := fun η hη ↦
      (hΨ'u η hη).mono fun n hn x ↦ by
        rw [show |Ψ n x - φε x| = |Ψ' n x - (-φ x - ε * χ x * ‖x - z₀‖ ^ 2)| by
          dsimp [Ψ, φε]; rw [← abs_neg]; congr 1; ring]
        exact hn x
    have hP := tendsto_posPartInt hσ0 hσ1 hp hz hΨc hΨL hΨM hΨu
    have hQ := tendsto_negPartInt hσ0 hσ1 hp hz hΨc hΨL hΨM hΨu
    have hclim := hc_lim z z₀ hz₀ hz
    have h2tend : Tendsto (fun n ↦ (2 : ℝ) ^ (1 / (pseq n - 1)) *
        max (negPartInt σ (pseq n) (Ψ n) (z n)) ((c n (z n)) ^ (1 / (pseq n - 1))))
        atTop (𝓝 (max (LInfPlus σ φε z₀) (cInf z₀))) := by
      simpa using (tendsto_const_rpow_inv_sub_one hp two_pos).mul (hQ.max hclim)
    have hineq : ∀ᶠ n in atTop,
        posPartInt σ (pseq n) (Ψ n) (z n) ≤ (2 : ℝ) ^ (1 / (pseq n - 1)) *
          max (negPartInt σ (pseq n) (Ψ n) (z n)) ((c n (z n)) ^ (1 / (pseq n - 1))) := by
      filter_upwards [hsol, htouch', hc_nonneg, hp.eventually (eventually_gt_atTop (1 / (1 - σ)))]
        with n hsoln ⟨hznU, hΨ'C01, hΨ'eq, hΨ'le⟩ hcn hpn
      have hpn1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hpn
      have hvisc : -c n (z n) ≤ LSp σ (pseq n) (Ψ n) (z n) := by
        rw [isViscSol_iff, isViscSubsol_def] at hsoln
        exact hsoln.2.2 (z n) hznU (Ψ n)
          ((isC01_iff _).mpr ⟨((isC01_iff _).mp hΨ'C01).1.neg, ((isC01_iff _).mp hΨ'C01).2.neg⟩)
          (by simp only [Ψ, Pi.neg_apply] at hΨ'eq ⊢; linarith)
          (fun x ↦ by have := hΨ'le x; simp only [Ψ, Pi.neg_apply] at this ⊢; linarith)
      rw [LSp_apply, fracPLapPointwise_eq_posPartInt_sub_negPartInt hσ0 hσ1 hpn (hΨc n)
        (hΨL n) (hΨM n) (z n)] at hvisc
      set Pn := posPartInt σ (pseq n) (Ψ n) (z n); set Qn := negPartInt σ (pseq n) (Ψ n) (z n)
      have hPn0 := posPartInt_nonneg σ (pseq n) (Ψ n) (z n)
      have hQn0 := negPartInt_nonneg σ (pseq n) (Ψ n) (z n)
      have hcn0 := hcn (z n) hznU
      have hsum : Pn ^ (pseq n - 1) ≤ 2 * max (Qn ^ (pseq n - 1)) (c n (z n)) := by
        linarith [le_max_left (Qn ^ (pseq n - 1)) (c n (z n)),
          le_max_right (Qn ^ (pseq n - 1)) (c n (z n))]
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hPn0 _) hsum
        (by positivity : 0 ≤ 1 / (pseq n - 1))
      rw [← Real.rpow_mul hPn0, mul_one_div_cancel (by linarith : pseq n - 1 ≠ 0),
        Real.rpow_one, Real.mul_rpow zero_le_two (le_max_of_le_right hcn0)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _))
      rcases le_total (Qn ^ (pseq n - 1)) (c n (z n)) with hm | hm
      · rw [max_eq_right hm]; exact le_max_right _ _
      · rw [max_eq_left hm, ← Real.rpow_mul hQn0,
          mul_one_div_cancel (by linarith : pseq n - 1 ≠ 0), Real.rpow_one]
        exact le_max_left _ _
    have hlim := le_of_tendsto_of_tendsto hP h2tend hineq
    have hpert := hC ε; rw [abs_of_pos hε] at hpert
    have hεC : ε * C ≤ δ / 2 := by
      have : ε * C = (δ / 2) * (C / (C + 1)) := by dsimp [ε]; field_simp
      rw [this]; exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    rw [LInf_def]
    rcases le_total (LInfPlus σ φε z₀) (cInf z₀) with hm | hm
    · rw [max_eq_right hm] at hlim
      linarith [(abs_sub_le_iff.mp hpert.2).1,
        le_max_right (LInfPlus σ φ z₀ + LInfMinus σ φ z₀) (LInfMinus σ φ z₀ + cInf z₀)]
    · rw [max_eq_left hm] at hlim
      linarith [(abs_sub_le_iff.mp hpert.1).1, (abs_sub_le_iff.mp hpert.2).1,
        le_max_left (LInfPlus σ φ z₀ + LInfMinus σ φ z₀) (LInfMinus σ φ z₀ + cInf z₀)]

/-- Viscosity stability as $p_n \to \infty$ for fractional $p_n$-harmonic functions
$L_{\sigma,p_n} v_n = 0$, yielding $L_{\sigma,\infty} v_\infty = 0$ in $U$. -/
theorem visc_limit_harmonic [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {pseq : ℕ → ℝ} (hp : Tendsto pseq atTop atTop)
    {v : ℕ → Rn N → ℝ} {vInf : Rn N → ℝ} (hvInf : MemC0 Ω vInf)
    (hunif : Tendsto (fun n ↦ sSup (Set.range fun x ↦ |v n x - vInf x|)) atTop (𝓝 0))
    (hsol : ∀ᶠ n in atTop, IsViscSol Ω U (LSp σ (pseq n)) (fun _ ↦ 0) (v n)) :
    IsViscSol Ω U (LInf σ) (fun _ ↦ 0) vInf := by
  have heig := visc_limit_eigenvalue hΩo hΩb hUo hUΩ hσ0 hσ1 hp hvInf hunif
    (c := fun _ _ ↦ 0) (cInf := fun _ ↦ 0)
    (Filter.Eventually.of_forall fun _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) continuousOn_const
    (fun _ _ _ _ ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hp.eventually (eventually_gt_atTop 1)] with n hpn
      rw [Real.zero_rpow (by positivity : 1 / (pseq n - 1) ≠ 0)]))
    (by simpa using hsol)
  have hmax_eq : ∀ (φ : Rn N → ℝ) (z : Rn N), IsC01 φ →
      max (LInf σ φ z) (LInfMinus σ φ z + 0) = LInf σ φ z := fun φ z hφ ↦ by
    obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφ
    have hpos : 0 ≤ LInfPlus σ φ z := by
      have h := LInfPlusLiteral_nonneg_of_lip_bdd hσ0 hσ1 (φ := -φ)
        (fun a b ↦ by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hφL a b)
        (fun a ↦ by simpa using hφM a) z
      have heq : LInfPlusLiteral σ (-φ) z = LInfPlus σ φ z := by
        rw [LInfPlusLiteral_def, LInfPlus_def]
        congr 1; ext r; simp only [mem_image, Set.mem_ofPred_eq, Pi.neg_apply]
        constructor <;> (rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ring⟩)
      rwa [heq] at h
    rw [add_zero, LInf_def, max_eq_left (by linarith)]
  rw [isViscSol_iff, isViscSupersol_def, isViscSubsol_def] at heig ⊢
  exact ⟨⟨heig.1.1, fun z hz φ hφ hφz hφle ↦ by
      have := heig.1.2 z hz φ hφ hφz hφle; rwa [hmax_eq φ z hφ] at this⟩,
    ⟨heig.2.1, fun z hz φ hφ hφz hφge ↦ by
      have := heig.2.2 z hz φ hφ hφz hφge; rwa [hmax_eq φ z hφ] at this⟩⟩


end

end Papers.arxiv_2304_00315
