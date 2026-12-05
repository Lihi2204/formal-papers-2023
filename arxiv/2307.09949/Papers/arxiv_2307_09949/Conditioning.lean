module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2307_09949.Models

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moment Concentration and Conditioning Equivalence

This module formalizes the polynomial moments and variances of the shifted geometric arc-length
distribution $\mathrm{Geo}(1/L)$, empirical mean and second-moment concentration bounds for
independent arc lengths, the explicit rotation-augmented bijection between positive compositions and
cycle-cut configurations, irreducibility of every realization of the reconnected cycle model
$H_n(A)$ for $A \in \mathcal{A}_{c,\alpha}$, and the model conditioning equivalence between
$H_n(A)$ and the reconnected arcs model $G_L(A)$ conditioned on $\sum_{i=1}^k L_i = n$ from
`arXiv:2307.09949` in Lean under standard Lean axioms.

## Main declarations

* **Shifted geometric moments and concentration bounds**: `integrable_pow_shiftedGeometricMeasure`,
  `integral_shiftedGeometricMeasure`, `integral_sq_shiftedGeometricMeasure`,
  `integral_cube_shiftedGeometricMeasure`, `integral_pow_four_shiftedGeometricMeasure`,
  `variance_shiftedGeometricMeasure`, `variance_sq_shiftedGeometricMeasure`,
  `variance_sq_shiftedGeometricMeasure_le`, `integral_abs_sub_cube_shiftedGeometricMeasure_le`,
  `measureReal_avg_arcLength_le_half`, `measureReal_avg_sq_arcLength_ge_four`,
  `measureReal_sum_sq_arcLength_gt_four`.
* **Positive compositions and cycle-cut bijection**: `PosComp`, `posCompFinset`,
  `mem_posCompFinset_iff`, `posCompPrefix`, `posCompRotEquivCycleCut`, `card_posComp_mul`,
  `card_posComp`, `arcNodeEquivFin`, `reconnectedCycleMatrix_posCompRotEquivCycleCut`.
* **Irreducibility and model conditioning equivalence**:
  `isIrreducible_reconnectedCycleMatrix_of_mem_classA`, `arcLengthLaw_real_sum_eq`,
  `cond_arcLengthLaw_eq_map_uniformOfFinset`, `cycleCutLaw_spectrum_eq_cond_arcLengthLaw`,
  `map_spectralGap_cycleCutLaw_eq_map_cond_arcLengthLaw`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Shifted geometric moments and centered cubic bound (Sections 3.1–3.2):
  `integrable_pow_shiftedGeometricMeasure`, `integral_shiftedGeometricMeasure`,
  `integral_sq_shiftedGeometricMeasure`, `integral_cube_shiftedGeometricMeasure`,
  `integral_pow_four_shiftedGeometricMeasure`, `variance_shiftedGeometricMeasure`,
  `variance_sq_shiftedGeometricMeasure`, `variance_sq_shiftedGeometricMeasure_le`,
  `integral_abs_sub_cube_shiftedGeometricMeasure_le`.
* Lemma 14: `measureReal_avg_arcLength_le_half`,
  `measureReal_avg_sq_arcLength_ge_four`, `measureReal_sum_sq_arcLength_gt_four`.
* Lemma 16 and irreducibility of $H_n(A)$:
  `PosComp`, `posCompFinset`, `mem_posCompFinset_iff`, `posCompRotEquivCycleCut`, `card_posComp`,
  `arcNodeEquivFin`, `reconnectedCycleMatrix_posCompRotEquivCycleCut`,
  `isIrreducible_reconnectedCycleMatrix_of_mem_classA`, `arcLengthLaw_real_sum_eq`,
  `cond_arcLengthLaw_eq_map_uniformOfFinset`, `cycleCutLaw_spectrum_eq_cond_arcLengthLaw`,
  `map_spectralGap_cycleCutLaw_eq_map_cond_arcLengthLaw`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Shifted Geometric Moments and Concentration Bounds -/

private noncomputable def geomUnitParam {L : ℝ} (hL : 1 ≤ L) : unitInterval :=
  ⟨1 / L, ⟨by positivity, div_le_one_of_le₀ hL (by positivity)⟩⟩

private lemma geomUnitParam_ne_zero {L : ℝ} (hL : 1 ≤ L) : geomUnitParam hL ≠ 0 := by
  intro h; have hval : (1 / L : ℝ) = 0 := congrArg Subtype.val h
  linarith [show (0 : ℝ) < 1 / L by positivity]

private lemma shiftedGeometricMeasure_eq_map {L : ℝ} (hL : 1 ≤ L) :
    shiftedGeometricMeasure L = (geometricMeasure (geomUnitParam hL)).map (· + 1) := by
  rw [shiftedGeometricMeasure_def, dite_eq_left hL]; rfl

private lemma integrable_pow_shiftedGeometric_aux {L : ℝ} (hL : 1 ≤ L) (r : ℕ) :
    Integrable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ r) (geometricMeasure (geomUnitParam hL)) := by
  set p := geomUnitParam hL
  have hp : p ≠ 0 := geomUnitParam_ne_zero hL
  rw [integrable_geometricMeasure_iff hp]
  set q : ℝ := (1 - (p : ℝ) + 1) / 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    change 0 < 1 / L; positivity
  have hq0 : 0 ≤ q := by have := p.2.2; dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hlt : ‖1 - (p : ℝ)‖ < q := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr p.2.2)]; dsimp [q]; linarith
  have ho := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt r hlt
  have hsum_q : Summable (fun y : ℕ ↦ q ^ y) := summable_geometric_of_lt_one hq0 hq1
  have hsum_pow : Summable (fun y : ℕ ↦ (y : ℝ) ^ r * (1 - (p : ℝ)) ^ y) := by
    refine Summable.of_norm_bounded_eventually_nat hsum_q ?_
    filter_upwards [ho.bound zero_lt_one] with y hy
    simpa [Real.norm_of_nonneg hq0] using hy
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun y ↦ by
    have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity) (fun y ↦ ?_) ((hsum_pow.comp_injective Nat.succ_injective).mul_left
      ((p : ℝ) * (2 : ℝ) ^ r))
  have hle : (((y + 1 + 1 : ℕ) : ℝ)) ≤ 2 * ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow : (((y + 1 + 1 : ℕ) : ℝ)) ^ r ≤ (2 : ℝ) ^ r * ((y + 1 : ℕ) : ℝ) ^ r := by
    calc (((y + 1 + 1 : ℕ) : ℝ)) ^ r ≤ (2 * ((y + 1 : ℕ) : ℝ)) ^ r :=
          pow_le_pow_left₀ (by positivity) hle r
      _ = (2 : ℝ) ^ r * ((y + 1 : ℕ) : ℝ) ^ r := mul_pow _ _ _
  have hnn : 0 ≤ (1 - (p : ℝ)) ^ (y + 1) := pow_nonneg (sub_nonneg.mpr p.2.2) _
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 - (p : ℝ)) ^ (y + 1) * (p : ℝ) * ((y + 1 + 1 : ℕ) : ℝ) ^ r
      ≤ (1 - (p : ℝ)) ^ (y + 1) * (p : ℝ) * ((2 : ℝ) ^ r * ((y + 1 : ℕ) : ℝ) ^ r) := by
        gcongr
    _ = (p : ℝ) * (2 : ℝ) ^ r * (((y + 1 : ℕ) : ℝ) ^ r * (1 - (p : ℝ)) ^ (y + 1)) := by ring

/-- Every polynomial moment `(m : ℝ) ^ r` is integrable under `shiftedGeometricMeasure L` for
$L \ge 1$. -/
theorem integrable_pow_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) (r : ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ) ^ r) (shiftedGeometricMeasure L) := by
  rw [shiftedGeometricMeasure_eq_map hL]
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mpr (integrable_pow_shiftedGeometric_aux hL r)

private lemma memLp_pow_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) (r : ℕ) :
    MemLp (fun m : ℕ ↦ (m : ℝ) ^ r) 2 (shiftedGeometricMeasure L) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
  refine (integrable_pow_shiftedGeometricMeasure hL (2 * r)).congr (ae_of_all _ fun m ↦ ?_)
  simp [← pow_mul, mul_comm r 2]

private lemma integral_geometricMeasure_shift {L : ℝ} (hL : 1 ≤ L) {g : ℕ → ℝ}
    (hg : Integrable g (geometricMeasure (geomUnitParam hL))) :
    ∫ y : ℕ, g y ∂geometricMeasure (geomUnitParam hL) =
      (1 / L) * g 0 + (1 - 1 / L) * ∫ y : ℕ, g (y + 1) ∂geometricMeasure (geomUnitParam hL) := by
  set p := geomUnitParam hL
  have hp : p ≠ 0 := geomUnitParam_ne_zero hL
  have hpval : (p : ℝ) = 1 / L := rfl
  have hs : Summable (fun y : ℕ ↦ ((1 - (p : ℝ)) ^ y * (p : ℝ)) * g y) := by
    have := (integrable_geometricMeasure_iff hp).mp hg
    refine Summable.of_norm_bounded this fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1)]
    rfl
  rw [integral_geometricMeasure' hp hg]
  simp_rw [smul_eq_mul]
  rw [hs.tsum_eq_zero_add]
  have h1 : ((1 - (p : ℝ)) ^ 0 * (p : ℝ)) * g 0 = (1 / L) * g 0 := by simp [hpval]
  rw [h1]; congr 1
  rcases eq_or_lt_of_le hL with rfl | hL1
  · have hp1 : (p : ℝ) = 1 := by simp [hpval]
    have hg1 : ∫ y : ℕ, g (y + 1) ∂geometricMeasure p = g 1 := by
      have hp_eq : p = 1 := Subtype.ext hp1
      rw [hp_eq, show (geometricMeasure (1 : unitInterval) : Measure ℕ) = Measure.dirac 0 by simp,
        integral_dirac]
    simp [hp1, hg1]
  · have hqpos : 0 < 1 - (p : ℝ) := by
      rw [hpval]; exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hL1)
    have hg1 : Integrable (fun y : ℕ ↦ g (y + 1)) (geometricMeasure p) := by
      rw [integrable_geometricMeasure_iff hp]
      have hs1 := (summable_nat_add_iff 1).mpr ((integrable_geometricMeasure_iff hp).mp hg)
      refine (hs1.mul_left (1 - (p : ℝ))⁻¹).congr fun y ↦ ?_
      change (1 - (p : ℝ))⁻¹ * ((1 - (p : ℝ)) ^ (y + 1) * (p : ℝ) * ‖g (y + 1)‖) =
        (1 - (p : ℝ)) ^ y * (p : ℝ) * ‖g (y + 1)‖
      rw [pow_succ']
      calc (1 - (p : ℝ))⁻¹ * (((1 - (p : ℝ)) * (1 - (p : ℝ)) ^ y) * (p : ℝ) * ‖g (y + 1)‖)
          = ((1 - (p : ℝ))⁻¹ * (1 - (p : ℝ))) *
              ((1 - (p : ℝ)) ^ y * (p : ℝ) * ‖g (y + 1)‖) := by ring
        _ = (1 - (p : ℝ)) ^ y * (p : ℝ) * ‖g (y + 1)‖ := by rw [inv_mul_cancel₀ hqpos.ne', one_mul]
    rw [integral_geometricMeasure' hp hg1]
    simp_rw [smul_eq_mul]
    rw [hpval, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    change ((1 - 1 / L) ^ (y + 1) * (1 / L)) * g (y + 1) =
      (1 - 1 / L) * (((1 - 1 / L) ^ y * (1 / L)) * g (y + 1))
    rw [pow_succ']; ring

private lemma integral_pow_shiftedGeometric_eq {L : ℝ} (hL : 1 ≤ L) (r : ℕ) :
    ∫ m : ℕ, (m : ℝ) ^ r ∂shiftedGeometricMeasure L =
      ∫ y : ℕ, ((y + 1 : ℕ) : ℝ) ^ r ∂geometricMeasure (geomUnitParam hL) := by
  rw [shiftedGeometricMeasure_eq_map hL,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private lemma integral_pow_shiftedGeometric_recur {L : ℝ} (hL : 1 ≤ L) (r : ℕ) :
    ∫ m : ℕ, (m : ℝ) ^ r ∂shiftedGeometricMeasure L =
      (1 / L) + (1 - 1 / L) * ∫ m : ℕ, ((m : ℝ) + 1) ^ r ∂shiftedGeometricMeasure L := by
  rw [integral_pow_shiftedGeometric_eq hL r,
    integral_geometricMeasure_shift hL (integrable_pow_shiftedGeometric_aux hL r),
    shiftedGeometricMeasure_eq_map hL,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [zero_add, Nat.cast_one, one_pow, mul_one, Nat.cast_add]

private lemma eq_of_shiftedGeometric_recur {L I R S : ℝ} (hL : 1 ≤ L)
    (hrec : I = 1 / L + (1 - 1 / L) * (I + R)) (hS : S = 1 + (L - 1) * R) : I = S := by
  have hL0 : L ≠ 0 := by linarith
  have h1 : (1 / L) * I = 1 / L + (1 - 1 / L) * R := by linarith
  calc I = L * ((1 / L) * I) := by field_simp [hL0]
    _ = L * (1 / L + (1 - 1 / L) * R) := by rw [h1]
    _ = S := by rw [hS]; field_simp [hL0]

/-- First moment `E[X] = L` for $X \sim \mathrm{Geo}(1/L)$ ($L \ge 1$). -/
theorem integral_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    ∫ m : ℕ, (m : ℝ) ∂shiftedGeometricMeasure L = L := by
  have hrec := integral_pow_shiftedGeometric_recur hL 1
  simp only [pow_one] at hrec
  have hi1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) := by
    simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1
  rw [integral_add hi1 (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul] at hrec
  exact eq_of_shiftedGeometric_recur hL hrec (by ring)

/-- Second moment `E[X^2] = 2 L^2 - L` for $X \sim \mathrm{Geo}(1/L)$ ($L \ge 1$). -/
theorem integral_sq_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    ∫ m : ℕ, (m : ℝ) ^ 2 ∂shiftedGeometricMeasure L = 2 * L ^ 2 - L := by
  have hrec := integral_pow_shiftedGeometric_recur hL 2
  have hi2 := integrable_pow_shiftedGeometricMeasure hL 2
  have hi1 : Integrable (fun m : ℕ ↦ 2 * (m : ℝ)) (shiftedGeometricMeasure L) :=
    (by simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1 :
      Integrable (fun m : ℕ ↦ (m : ℝ)) _).const_mul 2
  have hfun : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2) =
      (fun m : ℕ ↦ (m : ℝ) ^ 2) + ((fun m : ℕ ↦ 2 * (m : ℝ)) + fun _ : ℕ ↦ (1 : ℝ)) := by
    ext m; simp only [Pi.add_apply]; ring
  rw [hfun, integral_add' hi2 (hi1.add (integrable_const 1)),
    integral_add' hi1 (integrable_const 1)] at hrec
  simp only [integral_const_mul, integral_shiftedGeometricMeasure hL, integral_const,
    probReal_univ, one_smul] at hrec
  exact eq_of_shiftedGeometric_recur hL hrec (by ring)

/-- Third moment `E[X^3] = 6 L^3 - 6 L^2 + L` for $X \sim \mathrm{Geo}(1/L)$ ($L \ge 1$). -/
theorem integral_cube_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    ∫ m : ℕ, (m : ℝ) ^ 3 ∂shiftedGeometricMeasure L = 6 * L ^ 3 - 6 * L ^ 2 + L := by
  have hrec := integral_pow_shiftedGeometric_recur hL 3
  have hi3 := integrable_pow_shiftedGeometricMeasure hL 3
  have hi2 := (integrable_pow_shiftedGeometricMeasure hL 2).const_mul 3
  have hi1 : Integrable (fun m : ℕ ↦ 3 * (m : ℝ)) (shiftedGeometricMeasure L) :=
    (by simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1 :
      Integrable (fun m : ℕ ↦ (m : ℝ)) _).const_mul 3
  have hfun : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3) =
      (fun m : ℕ ↦ (m : ℝ) ^ 3) + ((fun m : ℕ ↦ 3 * (m : ℝ) ^ 2) +
        ((fun m : ℕ ↦ 3 * (m : ℝ)) + fun _ : ℕ ↦ (1 : ℝ))) := by
    ext m; simp only [Pi.add_apply]; ring
  rw [hfun, integral_add' hi3 (hi2.add (hi1.add (integrable_const 1))),
    integral_add' hi2 (hi1.add (integrable_const 1)),
    integral_add' hi1 (integrable_const 1)] at hrec
  simp only [integral_const_mul, integral_sq_shiftedGeometricMeasure hL,
    integral_shiftedGeometricMeasure hL, integral_const, probReal_univ, one_smul] at hrec
  exact eq_of_shiftedGeometric_recur hL hrec (by ring)

/-- Fourth moment `E[X^4] = 24 L^4 - 36 L^3 + 14 L^2 - L` for $X \sim \mathrm{Geo}(1/L)$
($L \ge 1$). -/
theorem integral_pow_four_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    ∫ m : ℕ, (m : ℝ) ^ 4 ∂shiftedGeometricMeasure L =
      24 * L ^ 4 - 36 * L ^ 3 + 14 * L ^ 2 - L := by
  have hrec := integral_pow_shiftedGeometric_recur hL 4
  have hi4 := integrable_pow_shiftedGeometricMeasure hL 4
  have hi3 := (integrable_pow_shiftedGeometricMeasure hL 3).const_mul 4
  have hi2 := (integrable_pow_shiftedGeometricMeasure hL 2).const_mul 6
  have hi1 : Integrable (fun m : ℕ ↦ 4 * (m : ℝ)) (shiftedGeometricMeasure L) :=
    (by simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1 :
      Integrable (fun m : ℕ ↦ (m : ℝ)) _).const_mul 4
  have hfun : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 4) =
      (fun m : ℕ ↦ (m : ℝ) ^ 4) + ((fun m : ℕ ↦ 4 * (m : ℝ) ^ 3) +
        ((fun m : ℕ ↦ 6 * (m : ℝ) ^ 2) + ((fun m : ℕ ↦ 4 * (m : ℝ)) + fun _ : ℕ ↦ (1 : ℝ)))) := by
    ext m; simp only [Pi.add_apply]; ring
  rw [hfun, integral_add' hi4 (hi3.add (hi2.add (hi1.add (integrable_const 1)))),
    integral_add' hi3 (hi2.add (hi1.add (integrable_const 1))),
    integral_add' hi2 (hi1.add (integrable_const 1)),
    integral_add' hi1 (integrable_const 1)] at hrec
  simp only [integral_const_mul, integral_cube_shiftedGeometricMeasure hL,
    integral_sq_shiftedGeometricMeasure hL, integral_shiftedGeometricMeasure hL, integral_const,
    probReal_univ, one_smul] at hrec
  exact eq_of_shiftedGeometric_recur hL hrec (by ring)

/-- Variance `Var(X) = L^2 - L` for $X \sim \mathrm{Geo}(1/L)$ ($L \ge 1$). -/
theorem variance_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    variance (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) = L ^ 2 - L := by
  have hmem : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (shiftedGeometricMeasure L) := by
    simpa only [pow_one] using memLp_pow_shiftedGeometricMeasure hL 1
  rw [variance_eq_sub hmem]
  have h1 : ∫ m : ℕ, (m : ℝ) ∂shiftedGeometricMeasure L = L :=
    integral_shiftedGeometricMeasure hL
  have h2 : ∫ m : ℕ, (m : ℝ) ^ 2 ∂shiftedGeometricMeasure L = 2 * L ^ 2 - L :=
    integral_sq_shiftedGeometricMeasure hL
  change (∫ m : ℕ, (m : ℝ) ^ 2 ∂shiftedGeometricMeasure L) -
      (∫ m : ℕ, (m : ℝ) ∂shiftedGeometricMeasure L) ^ 2 = L ^ 2 - L
  rw [h2, h1]; ring

/-- Exact variance `Var(X^2) = 20 L^4 - 32 L^3 + 13 L^2 - L` for $X \sim \mathrm{Geo}(1/L)$
($L \ge 1$). -/
theorem variance_sq_shiftedGeometricMeasure {L : ℝ} (hL : 1 ≤ L) :
    variance (fun m : ℕ ↦ (m : ℝ) ^ 2) (shiftedGeometricMeasure L) =
      20 * L ^ 4 - 32 * L ^ 3 + 13 * L ^ 2 - L := by
  have hmem := memLp_pow_shiftedGeometricMeasure hL 2
  rw [variance_eq_sub hmem]
  have h2 := integral_sq_shiftedGeometricMeasure hL
  have h4 := integral_pow_four_shiftedGeometricMeasure hL
  have hsq : ∫ m : ℕ, ((m : ℝ) ^ 2) ^ 2 ∂shiftedGeometricMeasure L =
      24 * L ^ 4 - 36 * L ^ 3 + 14 * L ^ 2 - L := by
    simpa only [show ∀ m : ℕ, ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 from fun m ↦ by ring] using h4
  change (∫ m : ℕ, ((m : ℝ) ^ 2) ^ 2 ∂shiftedGeometricMeasure L) -
      (∫ m : ℕ, (m : ℝ) ^ 2 ∂shiftedGeometricMeasure L) ^ 2 = _
  rw [hsq, h2]; ring

/-- Upper bound `Var(X^2) ≤ 20 L^4` for $X \sim \mathrm{Geo}(1/L)$ ($L \ge 1$). -/
theorem variance_sq_shiftedGeometricMeasure_le {L : ℝ} (hL : 1 ≤ L) :
    variance (fun m : ℕ ↦ (m : ℝ) ^ 2) (shiftedGeometricMeasure L) ≤ 20 * L ^ 4 := by
  rw [variance_sq_shiftedGeometricMeasure hL]
  have hpos : 0 ≤ 32 * L ^ 3 - 13 * L ^ 2 + L := by
    have : 32 * L ^ 3 - 13 * L ^ 2 + L = L * ((32 * L - 13) * L + 1) := by ring
    rw [this]; nlinarith
  linarith

/-- Centered absolute third-moment bound `E[|X - L|^3] ≤ 16 L^3` for $X \sim \mathrm{Geo}(1/L)$
($L \ge 1$). -/
theorem integral_abs_sub_cube_shiftedGeometricMeasure_le {L : ℝ} (hL : 1 ≤ L) :
    ∫ m : ℕ, |(m : ℝ) - L| ^ 3 ∂shiftedGeometricMeasure L ≤ 16 * L ^ 3 := by
  have hi1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) := by
    simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1
  have hi2 := integrable_pow_shiftedGeometricMeasure hL 2
  have hi3 := integrable_pow_shiftedGeometricMeasure hL 3
  have hmaj : Integrable (fun m : ℕ ↦
      (m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3)
      (shiftedGeometricMeasure L) :=
    ((hi3.add (hi2.const_mul _)).add (hi1.const_mul _)).add (integrable_const _)
  have hle : ∫ m : ℕ, |(m : ℝ) - L| ^ 3 ∂shiftedGeometricMeasure L ≤
      ∫ m : ℕ, ((m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3)
        ∂shiftedGeometricMeasure L := by
    refine integral_mono_of_nonneg (ae_of_all _ fun m ↦ pow_nonneg (abs_nonneg _) 3) hmaj
      (ae_of_all _ fun m ↦ ?_)
    have htri : |(m : ℝ) - L| ≤ (m : ℝ) + L := by
      calc |(m : ℝ) - L| ≤ |(m : ℝ)| + |L| := abs_sub _ _
        _ = (m : ℝ) + L := by
          rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (by linarith)]
    calc |(m : ℝ) - L| ^ 3 ≤ ((m : ℝ) + L) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 3
      _ = (m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3 := by ring
  have heval : ∫ m : ℕ, ((m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3)
      ∂shiftedGeometricMeasure L = 16 * L ^ 3 - 9 * L ^ 2 + L := by
    have h1 := integral_add ((hi3.add (hi2.const_mul (3 * L))).add (hi1.const_mul (3 * L ^ 2)))
      (integrable_const (L ^ 3))
    have h2 := integral_add (hi3.add (hi2.const_mul (3 * L))) (hi1.const_mul (3 * L ^ 2))
    have h3 := integral_add hi3 (hi2.const_mul (3 * L))
    simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_cube_shiftedGeometricMeasure hL, integral_sq_shiftedGeometricMeasure hL,
      integral_shiftedGeometricMeasure hL] at h1 h2 h3
    rw [h3] at h2; rw [h2] at h1; rw [h1]; ring
  have hdiff : 0 ≤ 9 * L ^ 2 - L := by nlinarith
  linarith [hle, heval]

private lemma memLp_coord_pow_arcLengthLaw (k : ℕ) {L : ℝ} (hL : 1 ≤ L) (r : ℕ) (i : Fin k) :
    MemLp (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ r) 2 (arcLengthLaw k L) :=
  (memLp_pow_shiftedGeometricMeasure hL r).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin k ↦ shiftedGeometricMeasure L) i)

private lemma integral_coord_pow_arcLengthLaw (k : ℕ) (L : ℝ) (r : ℕ) (i : Fin k) :
    ∫ ω : Fin k → ℕ, (ω i : ℝ) ^ r ∂arcLengthLaw k L =
      ∫ m : ℕ, (m : ℝ) ^ r ∂shiftedGeometricMeasure L := by
  exact (hasLaw_coord_arcLengthLaw k L i).integral_comp
    (f := fun m : ℕ ↦ (m : ℝ) ^ r) Measurable.of_discrete.aestronglyMeasurable

private lemma variance_coord_pow_arcLengthLaw (k : ℕ) (L : ℝ) (r : ℕ) (i : Fin k) :
    variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ r) (arcLengthLaw k L) =
      variance (fun m : ℕ ↦ (m : ℝ) ^ r) (shiftedGeometricMeasure L) := by
  have hmp : MeasurePreserving (fun ω : Fin k → ℕ ↦ ω i) (arcLengthLaw k L)
      (shiftedGeometricMeasure L) :=
    measurePreserving_eval (fun _ : Fin k ↦ shiftedGeometricMeasure L) i
  exact hmp.variance_fun_comp
    (f := fun m : ℕ ↦ (m : ℝ) ^ r) Measurable.of_discrete.aemeasurable

/-- Empirical mean lower-tail concentration inequality for independent $\mathrm{Geo}(1/L)$ arc
lengths: $\mathbb{P}(\frac{1}{k}\sum_{i=1}^k L_i \le L / 2) \le \frac{4}{k}$. -/
theorem measureReal_avg_arcLength_le_half {k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    (arcLengthLaw k L).real {ω : Fin k → ℕ |
      (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ≤ L / 2} ≤ 4 / (k : ℝ) := by
  set S : (Fin k → ℕ) → ℝ := fun ω ↦ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ)
  have hX_mem (i : Fin k) : MemLp (fun ω : Fin k → ℕ ↦ (ω i : ℝ)) 2 (arcLengthLaw k L) := by
    simpa only [pow_one] using memLp_coord_pow_arcLengthLaw k hL 1 i
  have hsum_mem : MemLp (fun ω : Fin k → ℕ ↦ ∑ i : Fin k, (ω i : ℝ)) 2 (arcLengthLaw k L) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hX_mem i
  have hS_mem : MemLp S 2 (arcLengthLaw k L) := hsum_mem.const_smul (1 / (k : ℝ))
  have hX_int (i : Fin k) : Integrable (fun ω : Fin k → ℕ ↦ (ω i : ℝ)) (arcLengthLaw k L) :=
    (hX_mem i).integrable one_le_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_mean : ∫ ω : Fin k → ℕ, S ω ∂arcLengthLaw k L = L := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    have hterm (i : Fin k) : ∫ ω : Fin k → ℕ, (ω i : ℝ) ∂arcLengthLaw k L = L := by
      have h := (integral_coord_pow_arcLengthLaw k L 1 i).trans
        (by simpa only [pow_one] using integral_shiftedGeometricMeasure hL)
      simpa only [pow_one] using h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hS_var : variance S (arcLengthLaw k L) = (L ^ 2 - L) / (k : ℝ) := by
    have hS_eq : S = (1 / (k : ℝ)) • ∑ i : Fin k, fun ω : Fin k → ℕ ↦ (ω i : ℝ) := by
      ext ω; simp [S]
    rw [hS_eq, variance_smul]
    have hind : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
        fun i j ↦ (fun ω : Fin k → ℕ ↦ (ω i : ℝ)) ⟂ᵢ[arcLengthLaw k L]
          (fun ω : Fin k → ℕ ↦ (ω j : ℝ)) := by
      intro i _ j _ hij
      exact ((iIndepFun_coord_arcLengthLaw k L).indepFun hij).comp
        Measurable.of_discrete Measurable.of_discrete
    rw [IndepFun.variance_sum (fun i _ ↦ hX_mem i) hind]
    have hv (i : Fin k) : variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ)) (arcLengthLaw k L) =
        L ^ 2 - L := by
      have h := (variance_coord_pow_arcLengthLaw k L 1 i).trans
        (by simpa only [pow_one] using variance_shiftedGeometricMeasure hL)
      simpa only [pow_one] using h
    simp_rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hsub : {ω : Fin k → ℕ | S ω ≤ L / 2} ⊆
      {ω : Fin k → ℕ | L / 2 ≤ |S ω - ∫ ω', S ω' ∂arcLengthLaw k L|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hS_mean] at hω ⊢
    exact (le_abs_self _).trans' (by linarith) |>.trans (abs_sub_comm _ _).le
  have hc_pos : 0 < L / 2 := by linarith
  have hcheb := meas_ge_le_variance_div_sq hS_mem hc_pos
  have hreal : (arcLengthLaw k L).real {ω : Fin k → ℕ | S ω ≤ L / 2} ≤
      variance S (arcLengthLaw k L) / (L / 2) ^ 2 := by
    calc (arcLengthLaw k L).real {ω : Fin k → ℕ | S ω ≤ L / 2}
        ≤ (arcLengthLaw k L).real
            {ω : Fin k → ℕ | L / 2 ≤ |S ω - ∫ ω', S ω' ∂arcLengthLaw k L|} :=
          measureReal_mono hsub
      _ ≤ (ENNReal.ofReal (variance S (arcLengthLaw k L) / (L / 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance S (arcLengthLaw k L) / (L / 2) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  refine hreal.trans ?_
  rw [hS_var]
  have hL0 : L ≠ 0 := by linarith
  have hle_L2 : (L ^ 2 - L) / (k : ℝ) ≤ L ^ 2 / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hk_pos.le
  calc ((L ^ 2 - L) / (k : ℝ)) / (L / 2) ^ 2
      ≤ (L ^ 2 / (k : ℝ)) / (L / 2) ^ 2 := div_le_div_of_nonneg_right hle_L2 (sq_nonneg _)
    _ = 4 / (k : ℝ) := by field_simp [hk_pos.ne', hL0]; ring

/-- Empirical second-moment upper-tail concentration inequality for independent $\mathrm{Geo}(1/L)$
arc lengths: $\mathbb{P}(\frac{1}{k}\sum_{i=1}^k L_i^2 \ge 4 L^2) \le \frac{5}{k}$. -/
theorem measureReal_avg_sq_arcLength_ge_four {k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    (arcLengthLaw k L).real {ω : Fin k → ℕ |
      4 * L ^ 2 ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤ 5 / (k : ℝ) := by
  set T : (Fin k → ℕ) → ℝ := fun ω ↦ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2
  have hX_mem (i : Fin k) : MemLp (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) 2 (arcLengthLaw k L) :=
    memLp_coord_pow_arcLengthLaw k hL 2 i
  have hsum_mem :
      MemLp (fun ω : Fin k → ℕ ↦ ∑ i : Fin k, (ω i : ℝ) ^ 2) 2 (arcLengthLaw k L) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hX_mem i
  have hT_mem : MemLp T 2 (arcLengthLaw k L) := hsum_mem.const_smul (1 / (k : ℝ))
  have hX_int (i : Fin k) : Integrable (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) (arcLengthLaw k L) :=
    (hX_mem i).integrable one_le_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hT_mean : ∫ ω : Fin k → ℕ, T ω ∂arcLengthLaw k L = 2 * L ^ 2 - L := by
    dsimp only [T]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    have hterm (i : Fin k) : ∫ ω : Fin k → ℕ, (ω i : ℝ) ^ 2 ∂arcLengthLaw k L =
        2 * L ^ 2 - L :=
      (integral_coord_pow_arcLengthLaw k L 2 i).trans (integral_sq_shiftedGeometricMeasure hL)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hT_var : variance T (arcLengthLaw k L) ≤ 20 * L ^ 4 / (k : ℝ) := by
    have hT_eq : T = (1 / (k : ℝ)) • ∑ i : Fin k, fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2 := by
      ext ω; simp [T]
    rw [hT_eq, variance_smul]
    have hind : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
        fun i j ↦ (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) ⟂ᵢ[arcLengthLaw k L]
          (fun ω : Fin k → ℕ ↦ (ω j : ℝ) ^ 2) := by
      intro i _ j _ hij
      exact ((iIndepFun_coord_arcLengthLaw k L).indepFun hij).comp
        (φ := fun m : ℕ ↦ (m : ℝ) ^ 2) (ψ := fun m : ℕ ↦ (m : ℝ) ^ 2)
        Measurable.of_discrete Measurable.of_discrete
    rw [IndepFun.variance_sum (fun i _ ↦ hX_mem i) hind]
    have hv (i : Fin k) :
        variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) (arcLengthLaw k L) ≤ 20 * L ^ 4 :=
      (variance_coord_pow_arcLengthLaw k L 2 i).le.trans (variance_sq_shiftedGeometricMeasure_le hL)
    have hsum_le : ∑ i : Fin k, variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) (arcLengthLaw k L) ≤
        (k : ℝ) * (20 * L ^ 4) := by
      calc ∑ i : Fin k, variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) (arcLengthLaw k L)
          ≤ ∑ _i : Fin k, (20 * L ^ 4) := Finset.sum_le_sum fun i _ ↦ hv i
        _ = (k : ℝ) * (20 * L ^ 4) := by simp
    calc (1 / (k : ℝ)) ^ 2 *
            ∑ i : Fin k, variance (fun ω : Fin k → ℕ ↦ (ω i : ℝ) ^ 2) (arcLengthLaw k L)
        ≤ (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (20 * L ^ 4)) := by gcongr
      _ = 20 * L ^ 4 / (k : ℝ) := by field_simp [hk_pos.ne']
  have hsub : {ω : Fin k → ℕ | 4 * L ^ 2 ≤ T ω} ⊆
      {ω : Fin k → ℕ | 2 * L ^ 2 ≤ |T ω - ∫ ω', T ω' ∂arcLengthLaw k L|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hT_mean] at hω ⊢
    exact (by linarith : 2 * L ^ 2 ≤ T ω - (2 * L ^ 2 - L)).trans (le_abs_self _)
  have hc_pos : 0 < 2 * L ^ 2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hT_mem hc_pos
  have hreal : (arcLengthLaw k L).real {ω : Fin k → ℕ | 4 * L ^ 2 ≤ T ω} ≤
      variance T (arcLengthLaw k L) / (2 * L ^ 2) ^ 2 := by
    calc (arcLengthLaw k L).real {ω : Fin k → ℕ | 4 * L ^ 2 ≤ T ω}
        ≤ (arcLengthLaw k L).real
            {ω : Fin k → ℕ | 2 * L ^ 2 ≤ |T ω - ∫ ω', T ω' ∂arcLengthLaw k L|} :=
          measureReal_mono hsub
      _ ≤ (ENNReal.ofReal (variance T (arcLengthLaw k L) / (2 * L ^ 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance T (arcLengthLaw k L) / (2 * L ^ 2) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  refine hreal.trans ?_
  have hL0 : L ≠ 0 := by linarith
  calc variance T (arcLengthLaw k L) / (2 * L ^ 2) ^ 2
      ≤ (20 * L ^ 4 / (k : ℝ)) / (2 * L ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hT_var (sq_nonneg _)
    _ = 5 / (k : ℝ) := by field_simp [hk_pos.ne', hL0]; ring

/-- Strict unnormalized upper-tail bound for the sum of squared $\mathrm{Geo}(1/L)$ arc lengths:
$\mathbb{P}(\sum_{i=1}^k L_i^2 > 4 k L^2) \le \frac{5}{k}$. -/
theorem measureReal_sum_sq_arcLength_gt_four {k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    (arcLengthLaw k L).real {ω : Fin k → ℕ |
      4 * (k : ℝ) * L ^ 2 < ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤ 5 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_avg_sq_arcLength_ge_four hk hL)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc 4 * L ^ 2 = (1 / (k : ℝ)) * (4 * (k : ℝ) * L ^ 2) := by field_simp [hk_pos.ne']
    _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2 := by gcongr

/-! ### 2. Conditioning Equivalence and Irreducibility of $H_n(A)$ -/

/-- Positive-coordinate compositions of $n$ into $k$ parts: tuples
$\omega : \mathrm{Fin}\,k \to \mathbb{N}$ satisfying $\omega_i \ge 1$ for all $i$ and
$\sum_{i=1}^k \omega_i = n$. -/
@[ext] structure PosComp (n k : ℕ) : Type where
  /-- Underlying tuple of positive integer arc lengths. -/
  val : Fin k → ℕ
  one_le : ∀ i : Fin k, 1 ≤ val i
  sum_eq : ∑ i : Fin k, val i = n

/-- Finite set of positive-coordinate compositions of $n$ into $k$ parts in `Fin k → ℕ`. -/
def posCompFinset (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun ω ↦ ∑ i : Fin k, ω i = n

lemma posCompFinset_def (n k : ℕ) :
    posCompFinset n k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun ω ↦ ∑ i : Fin k, ω i = n :=
  rfl

@[simp, grind =] lemma mem_posCompFinset_iff {n k : ℕ} {ω : Fin k → ℕ} :
    ω ∈ posCompFinset n k ↔ (∀ i : Fin k, 1 ≤ ω i) ∧ ∑ i : Fin k, ω i = n := by
  simp only [posCompFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩, fun h ↦ ⟨fun i ↦ ⟨h.1 i, ?_⟩, h.2⟩⟩
  calc ω i ≤ ∑ j : Fin k, ω j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ω j)) (Finset.mem_univ i)
    _ = n := h.2

/-- Canonical equivalence between `{ω // ω ∈ posCompFinset n k}` and `PosComp n k`. -/
def posCompFinsetEquiv (n k : ℕ) : {ω // ω ∈ posCompFinset n k} ≃ PosComp n k where
  toFun ω :=
    let h := mem_posCompFinset_iff.mp ω.2
    ⟨ω.1, h.1, h.2⟩
  invFun ω := ⟨ω.val, mem_posCompFinset_iff.mpr ⟨ω.one_le, ω.sum_eq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePosComp (n k : ℕ) : Fintype (PosComp n k) :=
  Fintype.ofEquiv {ω // ω ∈ posCompFinset n k} (posCompFinsetEquiv n k)

instance instMeasurableSpacePosComp (n k : ℕ) : MeasurableSpace (PosComp n k) := ⊤

instance instDiscreteMeasurableSpacePosComp (n k : ℕ) : DiscreteMeasurableSpace (PosComp n k) :=
  ⟨fun _ ↦ trivial⟩

@[simp] lemma card_posCompFinset (n k : ℕ) :
    (posCompFinset n k).card = Fintype.card (PosComp n k) := by
  rw [← Fintype.card_coe, Fintype.card_congr (posCompFinsetEquiv n k)]

/-- Prefix sum $\sum_{t \le i} \omega_t$ of a positive composition
$\omega \in \mathrm{PosComp}\,n\,k$. -/
def posCompPrefix {n k : ℕ} (ω : PosComp n k) (i : Fin k) : ℕ :=
  ∑ t ∈ Finset.univ.filter (· ≤ i), ω.val t

lemma posCompPrefix_def {n k : ℕ} (ω : PosComp n k) (i : Fin k) :
    posCompPrefix ω i = ∑ t ∈ Finset.univ.filter (· ≤ i), ω.val t := rfl

lemma posCompPrefix_zero {n k : ℕ} (ω : PosComp n k) (hk : 0 < k) :
    posCompPrefix ω ⟨0, hk⟩ = ω.val ⟨0, hk⟩ := by
  have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.le_def]; omega
  rw [posCompPrefix_def, hfilt, Finset.sum_singleton]

lemma posCompPrefix_succ {n k : ℕ} (ω : PosComp n k) (i : Fin k) (hi : i.val + 1 < k) :
    posCompPrefix ω ⟨i.val + 1, hi⟩ = posCompPrefix ω i + ω.val ⟨i.val + 1, hi⟩ := by
  have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨i.val + 1, hi⟩) =
      insert ⟨i.val + 1, hi⟩ ((Finset.univ : Finset (Fin k)).filter (· ≤ i)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_def]; omega
  have hnot : (⟨i.val + 1, hi⟩ : Fin k) ∉ (Finset.univ : Finset (Fin k)).filter (· ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [posCompPrefix_def, posCompPrefix_def, hfilt, Finset.sum_insert hnot, add_comm]

lemma posCompPrefix_last {n k : ℕ} (ω : PosComp n k) (hk : 0 < k) :
    posCompPrefix ω ⟨k - 1, Nat.sub_lt hk one_pos⟩ = n := by
  have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨k - 1, Nat.sub_lt hk one_pos⟩) =
      Finset.univ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
  rw [posCompPrefix_def, hfilt, ω.sum_eq]

lemma posCompPrefix_le {n k : ℕ} (ω : PosComp n k) (i : Fin k) :
    posCompPrefix ω i ≤ n := by
  calc posCompPrefix ω i ≤ ∑ t : Fin k, ω.val t :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n := ω.sum_eq

lemma posComp_le_prefix {n k : ℕ} (ω : PosComp n k) (i : Fin k) :
    ω.val i ≤ posCompPrefix ω i :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

lemma posComp_head_le_prefix {n k : ℕ} (ω : PosComp n k) (i : Fin k) :
    ω.val ⟨0, i.pos⟩ ≤ posCompPrefix ω i :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩)

lemma posComp_step_le {n k : ℕ} (ω : PosComp n k) {a b : Fin k} (hab : a < b) :
    posCompPrefix ω a ≤ posCompPrefix ω b - ω.val b := by
  have hsub : Finset.univ.filter (· ≤ a) ⊆ (Finset.univ.filter (· ≤ b)).erase b := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_erase.mpr ⟨(hx.trans_lt hab).ne,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans hab.le⟩⟩
  have hsum1 : posCompPrefix ω a ≤ ∑ x ∈ (Finset.univ.filter (· ≤ b)).erase b, ω.val x :=
    Finset.sum_le_sum_of_subset hsub
  have hb_mem : b ∈ Finset.univ.filter (· ≤ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩
  have hsum2 := Finset.sum_erase_add (Finset.univ.filter (· ≤ b)) ω.val hb_mem
  change ∑ x ∈ (Finset.univ.filter (· ≤ b)).erase b, ω.val x + ω.val b = posCompPrefix ω b at hsum2
  omega

lemma posCompPrefix_sub_zero_zero {n k : ℕ} (ω : PosComp n k) (hk : 0 < k) :
    posCompPrefix ω ⟨0, hk⟩ - ω.val ⟨0, hk⟩ = 0 := by
  rw [posCompPrefix_zero ω hk, Nat.sub_self]

lemma posCompPrefix_sub_head_lt {n k : ℕ} (ω : PosComp n k) (i : Fin k) :
    posCompPrefix ω i - ω.val ⟨0, i.pos⟩ < n := by
  have := posComp_head_le_prefix ω i
  have := ω.one_le ⟨0, i.pos⟩
  have := posCompPrefix_le ω i
  omega

lemma posCompPrefix_sub_sub_one_strictMono {n k : ℕ} (ω : PosComp n k) :
    StrictMono (fun j : Fin k ↦ posCompPrefix ω j - ω.val ⟨0, j.pos⟩) := by
  intro i j hij; dsimp only
  have h0_eq : (⟨0, i.pos⟩ : Fin k) = ⟨0, j.pos⟩ := rfl
  have := posComp_head_le_prefix ω i
  have := posComp_step_le ω hij
  have := posComp_le_prefix ω j
  have := ω.one_le j
  rw [← h0_eq]; omega

lemma posComp_pos_of_fin {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n) : 1 ≤ k := by
  by_contra! hk0
  have hk : k = 0 := by omega
  subst hk
  have h0 : 0 = n := by simpa using ω.sum_eq
  exact absurd h0 (by have := e₁.pos; omega)

/-- Forward map sending a positive composition $\omega$ and starting cut tail $e_1$ to the
corresponding `CycleCutConfig n k`. -/
def posCompToCycleCut {n k : ℕ} (p : PosComp n k × Fin n) : CycleCutConfig n k :=
  let ω := p.1
  let e₁ := p.2
  let hk : 1 ≤ k := posComp_pos_of_fin ω e₁
  let f : Fin k → Fin n := fun i ↦ cyclicShift e₁ (posCompPrefix ω i - ω.val ⟨0, i.pos⟩)
  have hinj : Function.Injective f := by
    have hne : ∀ {a b : Fin k}, a < b → f a ≠ f b := fun {a b} hab heq ↦ by
      have hdist := congrArg (cyclicDist e₁) heq
      rw [cyclicDist_cyclicShift e₁ (posCompPrefix_sub_head_lt ω a),
        cyclicDist_cyclicShift e₁ (posCompPrefix_sub_head_lt ω b)] at hdist
      exact (posCompPrefix_sub_sub_one_strictMono ω hab).ne hdist
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hne h hij).elim
    · rfl
    · exact (hne h hij.symm).elim
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have he₁ : e₁ ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, by
      dsimp only [f]; rw [posCompPrefix_sub_zero_zero ω hk, cyclicShift_zero]⟩
  ⟨(Finset.univ.image f, e₁), ⟨hcard, he₁⟩⟩

lemma posCompToCycleCut_cutTail {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n) (i : Fin k) :
    cutTail (posCompToCycleCut (ω, e₁)) i =
      cyclicShift e₁ (posCompPrefix ω i - ω.val ⟨0, i.pos⟩) := by
  set cfg := posCompToCycleCut (ω, e₁)
  apply cyclicDist_injective e₁
  have hcfg2 : cfg.val.2 = e₁ := rfl
  have hcardD : (cfg.val.1.image (cyclicDist cfg.val.2)).card = k := by
    rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1]
  have hfmem : ∀ j : Fin k,
      posCompPrefix ω j - ω.val ⟨0, j.pos⟩ ∈ cfg.val.1.image (cyclicDist cfg.val.2) := fun j ↦ by
    rw [hcfg2]
    refine Finset.mem_image.mpr ⟨cyclicShift e₁ (posCompPrefix ω j - ω.val ⟨0, j.pos⟩), ?_,
      cyclicDist_cyclicShift e₁ (posCompPrefix_sub_head_lt ω j)⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have huniq := congrFun
    (Finset.orderEmbOfFin_unique hcardD hfmem (posCompPrefix_sub_sub_one_strictMono ω)).symm i
  rw [← hcfg2, cyclicDist_cutTail_eq_orderEmbOfFin, huniq, hcfg2,
    cyclicDist_cyclicShift e₁ (posCompPrefix_sub_head_lt ω i)]

/-- Arc lengths recovered from the sorted cut tails of a `CycleCutConfig n k`: the $0$-th arc wraps
from `cutTail cfg (k - 1)` to `e₁`, and for $i > 0$ the $i$-th arc spans from `cutTail cfg (i - 1)`
to `cutTail cfg i`. -/
def cycleCutArcLengths {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) : ℕ :=
  if hi : i.val = 0 then
    n - cyclicDist cfg.val.2 (cutTail cfg ⟨k - 1, Nat.sub_lt i.pos one_pos⟩)
  else
    cyclicDist cfg.val.2 (cutTail cfg i) -
      cyclicDist cfg.val.2 (cutTail cfg ⟨i.val - 1, by omega⟩)

lemma cycleCutArcLengths_prefix_sum {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    ∑ t ∈ Finset.univ.filter (· ≤ i), cycleCutArcLengths cfg t =
      cycleCutArcLengths cfg ⟨0, i.pos⟩ + cyclicDist cfg.val.2 (cutTail cfg i) := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hfilt, Finset.sum_singleton, cutTail_zero cfg hm, cyclicDist_self, add_zero]
  | succ m ih =>
    have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨m + 1, hm⟩) =
        insert ⟨m + 1, hm⟩
          ((Finset.univ : Finset (Fin k)).filter (· ≤ (⟨m, by omega⟩ : Fin k))) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    have hnot : (⟨m + 1, hm⟩ : Fin k) ∉
        (Finset.univ : Finset (Fin k)).filter (· ≤ (⟨m, by omega⟩ : Fin k)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
    dsimp only [cycleCutArcLengths]
    rw [dite_eq_right (Nat.succ_ne_zero m)]
    have hprev_eq : (⟨(m + 1) - 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := rfl
    rw [hprev_eq]
    have hlt : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ := by simp [Fin.lt_def]
    have hsm :
        cyclicDist cfg.val.2 (cutTail cfg ⟨m, by omega⟩) <
          cyclicDist cfg.val.2 (cutTail cfg ⟨m + 1, hm⟩) :=
      cutTail_cyclicDist_strictMono cfg hlt
    omega

/-- Inverse map recovering the arc-length composition and starting cut tail from a
`CycleCutConfig n k`. -/
def cycleCutToPosComp {n k : ℕ} (cfg : CycleCutConfig n k) : PosComp n k × Fin n :=
  have hk : 0 < k := (cycleCutConfig_pos_of_mem cfg).1
  have hL_ge : ∀ i : Fin k, 1 ≤ cycleCutArcLengths cfg i := fun i ↦ by
    dsimp only [cycleCutArcLengths]; split_ifs with hi
    · have := cyclicDist_lt cfg.val.2 (cutTail cfg ⟨k - 1, Nat.sub_lt i.pos one_pos⟩); omega
    · have hsm :
          cyclicDist cfg.val.2 (cutTail cfg ⟨i.val - 1, by omega⟩) <
            cyclicDist cfg.val.2 (cutTail cfg i) :=
        cutTail_cyclicDist_strictMono cfg (by simp [Fin.lt_def]; omega)
      omega
  have hL_sum : ∑ i : Fin k, cycleCutArcLengths cfg i = n := by
    have hlast := cycleCutArcLengths_prefix_sum cfg ⟨k - 1, Nat.sub_lt hk one_pos⟩
    have hfilt : (Finset.univ : Finset (Fin k)).filter (· ≤ ⟨k - 1, Nat.sub_lt hk one_pos⟩) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
    rw [hfilt] at hlast
    have h0 : cycleCutArcLengths cfg ⟨0, hk⟩ =
        n - cyclicDist cfg.val.2 (cutTail cfg ⟨k - 1, Nat.sub_lt hk one_pos⟩) := by
      dsimp only [cycleCutArcLengths]; rw [dite_eq_left rfl]
    have hlt := cyclicDist_lt cfg.val.2 (cutTail cfg ⟨k - 1, Nat.sub_lt hk one_pos⟩)
    omega
  (⟨cycleCutArcLengths cfg, hL_ge, hL_sum⟩, cfg.val.2)

lemma cycleCutToPosComp_prefix_sub {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    posCompPrefix (cycleCutToPosComp cfg).1 i -
        (cycleCutToPosComp cfg).1.val ⟨0, i.pos⟩ =
      cyclicDist cfg.val.2 (cutTail cfg i) := by
  change (∑ t ∈ Finset.univ.filter (· ≤ i), cycleCutArcLengths cfg t) -
      cycleCutArcLengths cfg ⟨0, i.pos⟩ = _
  rw [cycleCutArcLengths_prefix_sum cfg i, Nat.add_sub_cancel_left]

/-- Explicit bijection `PosComp n k × Fin n ≃ CycleCutConfig n k`: given arc lengths
$(L_1, \dots, L_k)$ summing to $n$ and starting cut tail $e_1 \in \mathrm{Fin}\,n$, sets
$e_{i+1} = e_1 + \sum_{t=1}^{i+1} L_t - L_1 \pmod n$ (equivalently $b_1 = e_1 - L_1 + 1$,
$e_i = b_i + L_i - 1$, $b_{i+1} = e_i + 1 \pmod n$). -/
def posCompRotEquivCycleCut (n k : ℕ) :
    PosComp n k × Fin n ≃ CycleCutConfig n k where
  toFun := posCompToCycleCut
  invFun := cycleCutToPosComp
  left_inv p := by
    rcases p with ⟨ω, e₁⟩
    have hk : 1 ≤ k := posComp_pos_of_fin ω e₁
    apply Prod.ext
    · ext i
      have hcd (j : Fin k) :
          cyclicDist (posCompToCycleCut (ω, e₁)).val.2 (cutTail (posCompToCycleCut (ω, e₁)) j) =
            posCompPrefix ω j - ω.val ⟨0, j.pos⟩ := by
        change cyclicDist e₁ _ = _
        rw [posCompToCycleCut_cutTail,
          cyclicDist_cyclicShift e₁ (posCompPrefix_sub_head_lt ω j)]
      change cycleCutArcLengths (posCompToCycleCut (ω, e₁)) i = ω.val i
      dsimp only [cycleCutArcLengths]
      split_ifs with hi
      · obtain rfl : i = ⟨0, hk⟩ := Fin.ext hi
        rw [hcd ⟨k - 1, Nat.sub_lt hk one_pos⟩]
        have hle0 := posComp_head_le_prefix ω ⟨k - 1, Nat.sub_lt hk one_pos⟩
        rw [posCompPrefix_last ω hk] at hle0 ⊢
        omega
      · rw [hcd i, hcd ⟨i.val - 1, by omega⟩]
        have hsucc := posCompPrefix_succ ω ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have hieq : (⟨(i.val - 1) + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        rw [hieq] at hsucc
        have := posComp_head_le_prefix ω ⟨i.val - 1, by omega⟩
        omega
    · rfl
  right_inv cfg := by
    apply Subtype.ext; apply Prod.ext
    · ext u
      simp only [posCompToCycleCut, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        change cyclicShift cfg.val.2
            (posCompPrefix (cycleCutToPosComp cfg).1 i - (cycleCutToPosComp cfg).1.val ⟨0, i.pos⟩) ∈
          cfg.val.1
        rw [cycleCutToPosComp_prefix_sub cfg i, cyclicShift_cyclicDist]
        exact cutTail_mem cfg i
      · intro hu
        obtain ⟨i, rfl⟩ : u ∈ Set.range (cutTail cfg) := by rwa [range_cutTail cfg]
        refine ⟨i, ?_⟩
        change cyclicShift cfg.val.2
            (posCompPrefix (cycleCutToPosComp cfg).1 i - (cycleCutToPosComp cfg).1.val ⟨0, i.pos⟩) =
          cutTail cfg i
        rw [cycleCutToPosComp_prefix_sub cfg i, cyclicShift_cyclicDist]
    · rfl

/-- Cardinality identity `Fintype.card (PosComp n k) * n = n.choose k * k`. -/
theorem card_posComp_mul (n k : ℕ) :
    Fintype.card (PosComp n k) * n = n.choose k * k := by
  have h := Fintype.card_congr (posCompRotEquivCycleCut n k)
  simpa [Fintype.card_prod, Fintype.card_fin, card_cycleCutConfig] using h

/-- Exact formula `Fintype.card (PosComp n k) = (n - 1).choose (k - 1)` for $1 \le k \le n$. -/
theorem card_posComp {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card (PosComp n k) = (n - 1).choose (k - 1) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hmul : Fintype.card (PosComp n k) * n = (n - 1).choose (k - 1) * n := by
    rw [card_posComp_mul n k]
    rcases n with _ | n'
    · omega
    · rcases k with _ | k'
      · omega
      · simp only [Nat.add_sub_cancel]
        rw [mul_comm (n'.choose k') (n' + 1), Nat.add_one_mul_choose_eq]
  exact Nat.eq_of_mul_eq_mul_right hn hmul

lemma posCompPrefix_sub_self_lt {n k : ℕ} (ω : PosComp n k) (i : Fin k)
    {ℓ : ℕ} (hℓ : ℓ < ω.val i) :
    posCompPrefix ω i - ω.val i + ℓ < n := by
  have := posComp_le_prefix ω i; have := posCompPrefix_le ω i; omega

lemma posComp_decomp_unique {n k : ℕ} (ω : PosComp n k)
    {i₁ i₂ : Fin k} {ℓ₁ ℓ₂ : ℕ} (h₁ : ℓ₁ < ω.val i₁) (h₂ : ℓ₂ < ω.val i₂)
    (heq : posCompPrefix ω i₁ - ω.val i₁ + ℓ₁ = posCompPrefix ω i₂ - ω.val i₂ + ℓ₂) :
    i₁ = i₂ ∧ ℓ₁ = ℓ₂ := by
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have := posComp_step_le ω h; have := posComp_le_prefix ω i₁; omega
  · exact ⟨rfl, by omega⟩
  · have := posComp_step_le ω h; have := posComp_le_prefix ω i₂; omega

lemma posComp_exists_decomp {n k : ℕ} (ω : PosComp n k) {d : ℕ} (hd : d < n) :
    ∃ (i : Fin k) (ℓ : ℕ), ℓ < ω.val i ∧ d = posCompPrefix ω i - ω.val i + ℓ := by
  have hk : 0 < k := by
    by_contra! hk0
    obtain rfl : k = 0 := by omega
    have : 0 = n := by simpa using ω.sum_eq
    omega
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ d < posCompPrefix ω i
  have hs_ne : s.Nonempty := ⟨⟨k - 1, Nat.sub_lt hk one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [posCompPrefix_last ω hk]⟩⟩
  let i₀ := s.min' hs_ne
  have hi₀_lt : d < posCompPrefix ω i₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs_ne)).2
  have hi₀_prev : posCompPrefix ω i₀ - ω.val i₀ ≤ d := by
    rcases Nat.eq_zero_or_pos i₀.val with h0 | hpos
    · have hi0 : i₀ = ⟨0, hk⟩ := Fin.ext h0
      rw [hi0, posCompPrefix_zero ω hk, Nat.sub_self]; exact Nat.zero_le d
    · let iprev : Fin k := ⟨i₀.val - 1, by omega⟩
      have hiprev_lt : iprev < i₀ := by simp [iprev, Fin.lt_def]; omega
      have hnot : iprev ∉ s := fun hm ↦ (Finset.min'_le s iprev hm).not_gt hiprev_lt
      have hle : posCompPrefix ω iprev ≤ d := by simpa [s, Finset.mem_filter, not_lt] using hnot
      have hsucc := posCompPrefix_succ ω iprev (by dsimp [iprev]; omega)
      have hi0' : (⟨iprev.val + 1, by dsimp [iprev]; omega⟩ : Fin k) = i₀ :=
        Fin.ext (by dsimp [iprev]; omega)
      rw [hi0'] at hsucc; omega
  exact ⟨i₀, d - (posCompPrefix ω i₀ - ω.val i₀), by omega, by omega⟩

lemma arcNode_ext {k : ℕ} {L_vec : Fin k → ℕ} {i₁ i₂ : Fin k} {ℓ₁ ℓ₂ : ℕ}
    {h₁ : ℓ₁ < L_vec i₁} {h₂ : ℓ₂ < L_vec i₂} (hi : i₁ = i₂) (hℓ : ℓ₁ = ℓ₂) :
    (⟨i₁, ⟨ℓ₁, h₁⟩⟩ : ArcNode k L_vec) = ⟨i₂, ⟨ℓ₂, h₂⟩⟩ := by
  subst hi; subst hℓ; rfl

/-- Bijection between `ArcNode k ω.val` and `Fin n` matching `posCompRotEquivCycleCut`: using
`base = cyclicShift e₁ ((n + 1 - ω.val ⟨0, hk⟩) % n)` (= $b_1$), sends `⟨i, ⟨ℓ, hℓ⟩⟩` to
`cyclicShift base (posCompPrefix ω i - ω.val i + ℓ)` (the $\ell$-th vertex along arc $i$). -/
noncomputable def arcNodeEquivFin {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n) :
    ArcNode k ω.val ≃ Fin n :=
  let hk : 1 ≤ k := posComp_pos_of_fin ω e₁
  let base : Fin n := cyclicShift e₁ ((n + 1 - ω.val ⟨0, hk⟩) % n)
  let fwd : ArcNode k ω.val → Fin n := fun v ↦
    cyclicShift base (posCompPrefix ω v.1 - ω.val v.1 + v.2.val)
  { toFun := fwd
    invFun := fun u ↦
      let h := posComp_exists_decomp ω (cyclicDist_lt base u)
      ⟨Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
        (Classical.choose_spec (Classical.choose_spec h)).1⟩⟩
    left_inv := fun ⟨i, ⟨ℓ, hℓ⟩⟩ ↦ by
      have hlt : posCompPrefix ω i - ω.val i + ℓ < n := posCompPrefix_sub_self_lt ω i hℓ
      have hd : cyclicDist base (fwd ⟨i, ⟨ℓ, hℓ⟩⟩) = posCompPrefix ω i - ω.val i + ℓ :=
        cyclicDist_cyclicShift base hlt
      let h := posComp_exists_decomp ω (cyclicDist_lt base (fwd ⟨i, ⟨ℓ, hℓ⟩⟩))
      set i' := Classical.choose h
      set ℓ' := Classical.choose (Classical.choose_spec h)
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      have heq : posCompPrefix ω i' - ω.val i' + ℓ' = posCompPrefix ω i - ω.val i + ℓ := by
        rw [← hspec.2, hd]
      have huniq := posComp_decomp_unique ω hspec.1 hℓ heq
      exact arcNode_ext huniq.1 huniq.2
    right_inv := fun u ↦ by
      let h := posComp_exists_decomp ω (cyclicDist_lt base u)
      set i' := Classical.choose h
      set ℓ' := Classical.choose (Classical.choose_spec h)
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      change cyclicShift base (posCompPrefix ω i' - ω.val i' + ℓ') = u
      rw [← hspec.2, cyclicShift_cyclicDist] }

private lemma cyclicShift_add {n : ℕ} (base : Fin n) (a b : ℕ) :
    cyclicShift (cyclicShift base a) b = cyclicShift base (a + b) := by
  ext; simp [cyclicShift_def, Nat.add_assoc]

private lemma finRotate_eq_cyclicShift {n : ℕ} (u : Fin n) :
    finRotate n u = cyclicShift u 1 := by
  rcases n with _ | n'
  · exact u.elim0
  · ext
    rw [coe_finRotate, cyclicShift_def]
    split_ifs with h
    · simp [h, Fin.last]
    · have hlt : u.val + 1 < n' + 1 := by
        have := u.isLt; have : u.val ≠ n' := fun hv ↦ h (Fin.ext hv); omega
      simp [Nat.mod_eq_of_lt hlt]

private lemma arcNodeEquivFin_rotate_apply {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n)
    (v : ArcNode k ω.val) :
    arcNodeEquivFin ω e₁ v =
      cyclicShift e₁ ((n + 1 - ω.val ⟨0, posComp_pos_of_fin ω e₁⟩) % n +
        (posCompPrefix ω v.1 - ω.val v.1 + v.2.val)) := by
  simp only [arcNodeEquivFin, Equiv.coe_fn_mk, cyclicShift_add]

private lemma cyclicShift_mod {n : ℕ} (u : Fin n) (d : ℕ) :
    cyclicShift u (d % n) = cyclicShift u d := by
  ext; simp [cyclicShift_def, Nat.add_mod_mod]

private lemma arcNodeEquivFin_last {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n) (j : Fin k) :
    arcNodeEquivFin ω e₁ ⟨j, ⟨ω.val j - 1, by have := ω.one_le j; omega⟩⟩ =
      cutTail (posCompRotEquivCycleCut n k (ω, e₁)) j := by
  have hk := posComp_pos_of_fin ω e₁
  change _ = cutTail (posCompToCycleCut (ω, e₁)) j
  rw [posCompToCycleCut_cutTail, arcNodeEquivFin_rotate_apply]
  have hj_le := posComp_le_prefix ω j
  have h0_le : ω.val ⟨0, hk⟩ ≤ posCompPrefix ω j := posComp_head_le_prefix ω j
  have h1j : 1 ≤ ω.val j := ω.one_le j
  have h10 : 1 ≤ ω.val ⟨0, hk⟩ := ω.one_le ⟨0, hk⟩
  have h0n : ω.val ⟨0, hk⟩ ≤ n :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans ω.sum_eq.le
  rw [← cyclicShift_add, cyclicShift_mod, cyclicShift_add]
  ext; simp only [cyclicShift_def]
  have hsum : e₁.val + ((n + 1 - ω.val ⟨0, hk⟩) + (posCompPrefix ω j - ω.val j + (ω.val j - 1))) =
      (e₁.val + (posCompPrefix ω j - ω.val ⟨0, hk⟩)) + n := by omega
  rw [hsum, Nat.add_mod_right]

private lemma arcNodeEquivFin_zero {n k : ℕ} (ω : PosComp n k) (e₁ : Fin n) (i : Fin k) :
    arcNodeEquivFin ω e₁ ⟨i, ⟨0, ω.one_le i⟩⟩ =
      finRotate n (cutTail (posCompRotEquivCycleCut n k (ω, e₁)) ((finRotate k).symm i)) := by
  have hk := posComp_pos_of_fin ω e₁
  rw [finRotate_eq_cyclicShift]
  change _ = cyclicShift (cutTail (posCompToCycleCut (ω, e₁)) ((finRotate k).symm i)) 1
  rw [posCompToCycleCut_cutTail, arcNodeEquivFin_rotate_apply, cyclicShift_add]
  rw [← cyclicShift_add, cyclicShift_mod, cyclicShift_add]
  have h10 : 1 ≤ ω.val ⟨0, hk⟩ := ω.one_le ⟨0, hk⟩
  have h0n : ω.val ⟨0, hk⟩ ≤ n :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans ω.sum_eq.le
  have hi_le := posComp_le_prefix ω i
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · obtain rfl : i = ⟨0, hk⟩ := Fin.ext hi0
    have hrot : (finRotate k).symm ⟨0, hk⟩ = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
      apply (finRotate k).injective
      rw [Equiv.apply_symm_apply, finRotate_eq_cyclicShift]
      ext; simp only [cyclicShift_def]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.mod_self]
    rw [hrot, posCompPrefix_last ω hk, posCompPrefix_zero ω hk]
    ext; simp only [cyclicShift_def]
    have hsum1 :
        (n + 1 - ω.val ⟨0, hk⟩) + (ω.val ⟨0, hk⟩ - ω.val ⟨0, hk⟩ + 0) =
          n + 1 - ω.val ⟨0, hk⟩ := by omega
    have hsum2 : (n - ω.val ⟨0, hk⟩) + 1 = n + 1 - ω.val ⟨0, hk⟩ := by omega
    rw [hsum1, hsum2]
  · have hrot : (finRotate k).symm i = ⟨i.val - 1, by omega⟩ := by
      apply (finRotate k).injective
      rw [Equiv.apply_symm_apply, finRotate_eq_cyclicShift]
      ext; simp only [cyclicShift_def]
      have hi1 : i.val - 1 + 1 = i.val := by omega
      rw [hi1, Nat.mod_eq_of_lt i.isLt]
    rw [hrot]
    have hsucc := posCompPrefix_succ ω ⟨i.val - 1, by omega⟩ (by dsimp; omega)
    have hieq : (⟨(i.val - 1) + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    rw [hieq] at hsucc
    have h0prev : ω.val ⟨0, hk⟩ ≤ posCompPrefix ω ⟨i.val - 1, by omega⟩ :=
      posComp_head_le_prefix ω ⟨i.val - 1, by omega⟩
    ext; simp only [cyclicShift_def]
    have h1 : e₁.val + ((n + 1 - ω.val ⟨0, hk⟩) + (posCompPrefix ω i - ω.val i + 0)) =
        (e₁.val + (posCompPrefix ω ⟨i.val - 1, by omega⟩ - ω.val ⟨0, hk⟩ + 1)) + n := by omega
    rw [h1, Nat.add_mod_right]

/-- Structural conjugation isomorphism: relabeling `ArcNode k ω.val` by `arcNodeEquivFin ω e₁`
conjugates `reconnectedArcsMatrix A ω.val` into
`reconnectedCycleMatrix A (posCompRotEquivCycleCut n k (ω, e₁))`. -/
theorem reconnectedCycleMatrix_posCompRotEquivCycleCut {n k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (ω : PosComp n k) (e₁ : Fin n) :
    reconnectedCycleMatrix A (posCompRotEquivCycleCut n k (ω, e₁)) =
      (reconnectedArcsMatrix A ω.val).reindex (arcNodeEquivFin ω e₁) (arcNodeEquivFin ω e₁) := by
  set cfg := posCompRotEquivCycleCut n k (ω, e₁)
  set e := arcNodeEquivFin ω e₁
  ext w u
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨w_node, rfl⟩ := e.surjective w
  obtain ⟨u_node, rfl⟩ := e.surjective u
  simp only [Equiv.symm_apply_apply]
  rcases u_node with ⟨j, ⟨m, hm⟩⟩
  rcases w_node with ⟨i, ⟨ℓ, hℓ⟩⟩
  by_cases hlast : m + 1 = ω.val j
  · have hu_eq : e ⟨j, ⟨m, hm⟩⟩ = cutTail cfg j := by
      have hm_eq : (⟨m, hm⟩ : Fin (ω.val j)) = ⟨ω.val j - 1, by have := ω.one_le j; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hm_eq]; exact arcNodeEquivFin_last ω e₁ j
    rw [hu_eq, reconnectedCycleMatrix_apply_cutTail]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · have hw_eq : e ⟨i, ⟨0, hℓ⟩⟩ = finRotate n (cutTail cfg ((finRotate k).symm i)) :=
        arcNodeEquivFin_zero ω e₁ i
      rw [reconnectedArcsMatrix_apply_of_zero A ω.val ⟨i, ⟨0, hℓ⟩⟩ rfl ⟨j, ⟨m, hm⟩⟩,
        ite_eq_left hlast, hw_eq]
      rw [Finset.sum_eq_single ((finRotate k).symm i)]
      · simp
      · intro i' _ hi'
        have hne : finRotate n (cutTail cfg ((finRotate k).symm i)) ≠
            finRotate n (cutTail cfg i') :=
          fun h ↦ hi' (cutTail_injective cfg ((finRotate n).injective h)).symm
        exact ite_eq_right hne
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [reconnectedArcsMatrix_apply_of_pos A ω.val ⟨i, ⟨ℓ, hℓ⟩⟩ hℓ_pos ⟨j, ⟨m, hm⟩⟩]
      have hne_pair : ¬ (i = j ∧ m + 1 = ℓ) := by
        rintro ⟨rfl, hml⟩; omega
      rw [ite_eq_right hne_pair]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have hne : e ⟨i, ⟨ℓ, hℓ⟩⟩ ≠ finRotate n (cutTail cfg i') := by
        intro heq
        have hw' : e ⟨i, ⟨ℓ, hℓ⟩⟩ = e ⟨finRotate k i', ⟨0, ω.one_le _⟩⟩ := by
          rw [heq, arcNodeEquivFin_zero ω e₁ (finRotate k i'), Equiv.symm_apply_apply]
        have hinj := e.injective hw'
        have hval : ℓ = 0 := by
          have := congrArg (fun x : ArcNode k ω.val ↦ x.2.val) hinj
          simpa using this
        omega
      exact ite_eq_right hne
  · have hu_notMem : e ⟨j, ⟨m, hm⟩⟩ ∉ cfg.val.1 := by
      intro hmem
      obtain ⟨j', hj'⟩ : e ⟨j, ⟨m, hm⟩⟩ ∈ Set.range (cutTail cfg) := by
        rwa [range_cutTail cfg]
      rw [← arcNodeEquivFin_last ω e₁ j'] at hj'
      obtain ⟨rfl, hm'⟩ := Sigma.mk.inj_iff.mp (e.injective hj'.symm)
      have := congrArg Fin.val (eq_of_heq hm')
      dsimp at this; omega
    rw [reconnectedCycleMatrix_apply_of_notMem A cfg hu_notMem]
    have hrot_u : finRotate n (e ⟨j, ⟨m, hm⟩⟩) = e ⟨j, ⟨m + 1, by omega⟩⟩ := by
      rw [finRotate_eq_cyclicShift, arcNodeEquivFin_rotate_apply, arcNodeEquivFin_rotate_apply,
        cyclicShift_add]
      ext; simp [cyclicShift_def, add_assoc]
    rw [hrot_u]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · rw [reconnectedArcsMatrix_apply_of_zero A ω.val ⟨i, ⟨0, hℓ⟩⟩ rfl ⟨j, ⟨m, hm⟩⟩,
        ite_eq_right hlast]
      have hne : e ⟨i, ⟨0, hℓ⟩⟩ ≠ e ⟨j, ⟨m + 1, by omega⟩⟩ := fun heq ↦ by
        have := congrArg (fun x : ArcNode k ω.val ↦ x.2.val) (e.injective heq)
        simp at this
      exact ite_eq_right hne
    · rw [reconnectedArcsMatrix_apply_of_pos A ω.val ⟨i, ⟨ℓ, hℓ⟩⟩ hℓ_pos ⟨j, ⟨m, hm⟩⟩]
      have hiff : e ⟨i, ⟨ℓ, hℓ⟩⟩ = e ⟨j, ⟨m + 1, by omega⟩⟩ ↔ i = j ∧ m + 1 = ℓ := by
        constructor
        · intro heq
          have hinj := e.injective heq
          cases hinj
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp [hiff]

/-- Every realization of $H_n(A)$ is irreducible when $c > 0$, $k \ge 2$, and
$A \in \mathcal{A}_{c,\alpha}$. -/
theorem isIrreducible_reconnectedCycleMatrix_of_mem_classA {n k : ℕ} {c α : ℝ} (hc : 0 < c)
    (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k)
    (cfg : CycleCutConfig n k) : (reconnectedCycleMatrix A cfg).IsIrreducible := by
  obtain ⟨⟨ω, e₁⟩, rfl⟩ := (posCompRotEquivCycleCut n k).surjective cfg
  rw [reconnectedCycleMatrix_posCompRotEquivCycleCut]
  exact IsIrreducible.reindex (arcNodeEquivFin ω e₁)
    (isIrreducible_reconnectedArcsMatrix_of_mem_classA hc hk hA ω.one_le)

/-- Exact probability of a fixed sum event $\sum_{i=1}^k L_i = m$ under `arcLengthLaw k L`:
$\mathbb{P}(\sum_{i=1}^k L_i = m) = \binom{m-1}{k-1} L^{-k} (1 - 1/L)^{m-k}$ for $1 \le k \le m$
and $L \ge 1$. -/
theorem arcLengthLaw_real_sum_eq {k m : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) (hL : 1 ≤ L) :
    (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = m} =
      ((m - 1).choose (k - 1) : ℝ) * (1 / L) ^ k * (1 - 1 / L) ^ (m - k) := by
  set S : Finset (Fin k → ℕ) := posCompFinset m k
  have hset : {ω : Fin k → ℕ | ∑ i : Fin k, ω i = m} =
      ({ω : Fin k → ℕ | ∀ i : Fin k, 1 ≤ ω i} ∩ (S : Set (Fin k → ℕ))) ∪
        ({ω : Fin k → ℕ | (∃ i : Fin k, ω i = 0) ∧ ∑ i : Fin k, ω i = m}) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, S,
      mem_posCompFinset_iff]
    constructor
    · intro hsum
      by_cases hall : ∀ i : Fin k, 1 ≤ ω i
      · exact Or.inl ⟨hall, hall, hsum⟩
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact Or.inr ⟨⟨i, by omega⟩, hsum⟩
    · rintro (⟨_, _, hsum⟩ | ⟨_, hsum⟩) <;> exact hsum
  have hS_sub : (S : Set (Fin k → ℕ)) ⊆ {ω : Fin k → ℕ | ∀ i : Fin k, 1 ≤ ω i} := by
    intro ω hω; exact (mem_posCompFinset_iff.mp (Finset.mem_coe.mp hω)).1
  have hnull :
      arcLengthLaw k L {ω : Fin k → ℕ | (∃ i : Fin k, ω i = 0) ∧ ∑ i : Fin k, ω i = m} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_one_le_arcLengthLaw k hL))
    simp only [Set.mem_ofPred_eq, not_forall, not_le]
    obtain ⟨i, hi⟩ := hω.1
    exact ⟨i, by omega⟩
  have hmeas_eq : (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = m} =
      (arcLengthLaw k L).real (S : Set (Fin k → ℕ)) := by
    rw [hset, Set.inter_eq_right.mpr hS_sub, Measure.real, Measure.real]
    have hle1 : arcLengthLaw k L (S : Set (Fin k → ℕ)) ≤
        arcLengthLaw k L ((S : Set (Fin k → ℕ)) ∪
          {ω : Fin k → ℕ | (∃ i : Fin k, ω i = 0) ∧ ∑ i : Fin k, ω i = m}) :=
      measure_mono Set.subset_union_left
    have hle2 : arcLengthLaw k L ((S : Set (Fin k → ℕ)) ∪
          {ω : Fin k → ℕ | (∃ i : Fin k, ω i = 0) ∧ ∑ i : Fin k, ω i = m}) ≤
        arcLengthLaw k L (S : Set (Fin k → ℕ)) := by
      refine (measure_union_le _ _).trans ?_
      rw [hnull, add_zero]
    rw [le_antisymm hle2 hle1]
  rw [hmeas_eq]
  have hreal_sum : (arcLengthLaw k L).real (S : Set (Fin k → ℕ)) =
      ∑ ω ∈ S, (arcLengthLaw k L).real {ω} := by
    have hbiUnion : (S : Set (Fin k → ℕ)) = ⋃ ω ∈ S, ({ω} : Set (Fin k → ℕ)) := by
      ext ω; simp
    rw [hbiUnion, measureReal_biUnion_finset]
    · intro x _ y _ hxy; simp [hxy]
    · intro _ _; exact measurableSet_singleton _
  rw [hreal_sum]
  have hterm (ω : Fin k → ℕ) (hω : ω ∈ S) :
      (arcLengthLaw k L).real {ω} = (1 / L) ^ k * (1 - 1 / L) ^ (m - k) := by
    have hmem := mem_posCompFinset_iff.mp hω
    rw [arcLengthLaw_real_singleton hL hmem.1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    congr 1; congr 1
    have hsub1 : ∀ i : Fin k, (ω i - 1) + 1 = ω i := fun i ↦ Nat.sub_add_cancel (hmem.1 i)
    have hadd := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsub1 i
    rw [Finset.sum_add_distrib, hmem.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcardS : S.card = (m - 1).choose (k - 1) :=
    (card_posCompFinset m k).trans (card_posComp hk hkm)
  rw [hcardS, mul_assoc]

/-- Conditional distribution on `Fin k → ℕ` given `∑ i, ω i = n` equals the uniform distribution on
`posCompFinset n k`. -/
theorem cond_arcLengthLaw_eq_map_uniformOfFinset {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hL : 1 < L) :
    (arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}] =
      Measure.uniformOfFinset (posCompFinset n k) := by
  have hc_pos : 0 < (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} := by
    rw [arcLengthLaw_real_sum_eq hk hkn hL.le]
    have hch : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h1 : (0 : ℝ) < 1 / L := by positivity
    have h2 : (0 : ℝ) < 1 - 1 / L := sub_pos.mpr ((div_lt_one (by linarith)).mpr hL)
    positivity
  have hc_ne_zero : arcLengthLaw k L {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} ≠ 0 := by
    intro h0; simp [Measure.real, h0] at hc_pos
  have hcardS : (posCompFinset n k).card = (n - 1).choose (k - 1) :=
    (card_posCompFinset n k).trans (card_posComp hk hkn)
  have hS_ne : (posCompFinset n k).Nonempty := by
    rw [← Finset.card_pos, hcardS]; exact Nat.choose_pos (by omega)
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Measure.uniformOfFinset_apply_singleton]
  by_cases hω : ω ∈ posCompFinset n k
  · have hmem := mem_posCompFinset_iff.mp hω
    have hinter : {x : Fin k → ℕ | ∑ i : Fin k, x i = n} ∩ {ω} = {ω} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem.2, h⟩⟩
    rw [ite_eq_left hω, hinter]
    have hlhs :
        ((arcLengthLaw k L {ω' | ∑ i : Fin k, ω' i = n})⁻¹ * arcLengthLaw k L {ω}).toReal =
          ((posCompFinset n k).card : ℝ≥0∞)⁻¹.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      change ((arcLengthLaw k L).real {ω' | ∑ i : Fin k, ω' i = n})⁻¹ *
          (arcLengthLaw k L).real {ω} = ((posCompFinset n k).card : ℝ)⁻¹
      rw [arcLengthLaw_real_sum_eq hk hkn hL.le, arcLengthLaw_real_singleton hL.le hmem.1,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      have hsum_sub : ∑ i : Fin k, (ω i - 1) = n - k := by
        have hsub1 : ∀ i : Fin k, (ω i - 1) + 1 = ω i := fun i ↦ Nat.sub_add_cancel (hmem.1 i)
        have hadd := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsub1 i
        rw [Finset.sum_add_distrib, hmem.2, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one] at hadd
        omega
      rw [hsum_sub, hcardS]
      have hch0 : ((n - 1).choose (k - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have h1 : (1 / L) ^ k ≠ 0 := by positivity
      have h2 : (1 - 1 / L) ^ (n - k) ≠ 0 := by
        have : 0 < 1 - 1 / L := sub_pos.mpr ((div_lt_one (by linarith)).mpr hL)
        positivity
      field_simp [hch0, h1, h2]
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc_ne_zero) (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'))).mp hlhs
  · rw [ite_eq_right hω]
    by_cases hsum : ∑ i : Fin k, ω i = n
    · have hnotall : ¬ ∀ i : Fin k, 1 ≤ ω i := fun hall ↦
        hω (mem_posCompFinset_iff.mpr ⟨hall, hsum⟩)
      push Not at hnotall
      obtain ⟨i, hi⟩ := hnotall
      have hω0 : arcLengthLaw k L {ω} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_one_le_arcLengthLaw k hL.le))
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        simp only [Set.mem_ofPred_eq, not_forall, not_le]
        exact ⟨i, hi⟩
      have hinter : {x : Fin k → ℕ | ∑ i : Fin k, x i = n} ∩ {ω} = {ω} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hsum, h⟩⟩
      rw [hinter, hω0, mul_zero]
    · have hinter : {x : Fin k → ℕ | ∑ i : Fin k, x i = n} ∩ {ω} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, rfl⟩; exact hsum hx
      rw [hinter, measure_empty, mul_zero]

private lemma map_cycleCutLaw_eq_map_cond_arcLengthLaw_of_reindex {β : Type*} [MeasurableSpace β]
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V], Matrix V V ℝ → β)
    (hF : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (e : V ≃ W) (M : Matrix V V ℝ), F (M.reindex e e) = F M)
    {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) :
    (cycleCutLaw n k).map (fun cfg ↦ F (reconnectedCycleMatrix A cfg)) =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).map
        (fun ω ↦ F (reconnectedArcsMatrix A ω)) := by
  have hn0 : 0 < n := lt_of_lt_of_le hk hkn
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn0.ne') (ENNReal.natCast_ne_top n)
  rw [cond_arcLengthLaw_eq_map_uniformOfFinset hk hkn hL]
  have hpush_cyc : cycleCutLaw n k =
      ((Measure.uniformOfFinset (Finset.univ : Finset (PosComp n k))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))).map
          (posCompRotEquivCycleCut n k) := by
    refine Measure.ext_of_singleton fun cfg ↦ ?_
    rw [cycleCutLaw_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton cfg)]
    obtain ⟨⟨ω₀, e₀⟩, hcfg⟩ := (posCompRotEquivCycleCut n k).surjective cfg
    have hpre : posCompRotEquivCycleCut n k ⁻¹' {cfg} = {(ω₀, e₀)} := by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← hcfg]; exact (posCompRotEquivCycleCut n k).injective.eq_iff
    rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω₀),
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ e₀),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← Nat.cast_mul, card_posComp_mul n k]
  rw [hpush_cyc, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp :
      ((fun cfg ↦ F (reconnectedCycleMatrix A cfg)) ∘ posCompRotEquivCycleCut n k) =
        fun p : PosComp n k × Fin n ↦ F (reconnectedArcsMatrix A p.1.val) := by
    ext ⟨ω, e₁⟩
    simp only [Function.comp_apply]
    rw [reconnectedCycleMatrix_posCompRotEquivCycleCut, hF]
  rw [hcomp]
  have hprod_fst :
      (((Measure.uniformOfFinset (Finset.univ : Finset (PosComp n k))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))).map Prod.fst) =
      Measure.uniformOfFinset (Finset.univ : Finset (PosComp n k)) := by
    simp [Measure.map_fst_prod]
  have hfun_eq :
      (fun p : PosComp n k × Fin n ↦ F (reconnectedArcsMatrix A p.1.val)) =
        (fun ω : PosComp n k ↦ F (reconnectedArcsMatrix A ω.val)) ∘ Prod.fst := rfl
  rw [hfun_eq, ← Measure.map_map (measurable_of_finite _) measurable_fst, hprod_fst]
  have hunif_push :
      Measure.uniformOfFinset (posCompFinset n k) =
        (Measure.uniformOfFinset (Finset.univ : Finset (PosComp n k))).map PosComp.val := by
    refine Measure.ext_of_singleton fun ω ↦ ?_
    rw [Measure.uniformOfFinset_apply_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton ω)]
    by_cases hω : ω ∈ posCompFinset n k
    · have hpre : (PosComp.val : PosComp n k → Fin k → ℕ) ⁻¹' {ω} =
          {⟨ω, (mem_posCompFinset_iff.mp hω).1, (mem_posCompFinset_iff.mp hω).2⟩} := by
        ext x; simp [PosComp.ext_iff]
      rw [ite_eq_left hω, hpre, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_posCompFinset]
    · have hpre : (PosComp.val : PosComp n k → Fin k → ℕ) ⁻¹' {ω} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; exact hω (hx ▸ mem_posCompFinset_iff.mpr ⟨x.one_le, x.sum_eq⟩)
      rw [ite_eq_right hω, hpre, measure_empty]
  rw [hunif_push, Measure.map_map Measurable.of_discrete (measurable_of_finite _)]
  rfl

/-- Model conditioning equivalence for complex spectra: the distribution of
`spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal)` under `cycleCutLaw n k` equals the
distribution of `spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal)` under
`arcLengthLaw k L` conditioned on `∑ i, ω i = n` (for $1 \le k \le n$ and $L > 1$). -/
theorem cycleCutLaw_spectrum_eq_cond_arcLengthLaw {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) :
    (cycleCutLaw n k).map
        (fun cfg ↦ spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal)) =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).map
        (fun ω ↦ spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal)) :=
  map_cycleCutLaw_eq_map_cond_arcLengthLaw_of_reindex
    (fun M ↦ spectrum ℂ (M.map Complex.ofReal))
    (fun e M ↦ spectrum_reindex_complex e M) hk hkn hL A

/-- Model conditioning equivalence for the absolute spectral gap: the law of
`spectralGap (reconnectedCycleMatrix A cfg)` under `cycleCutLaw n k` equals the law of
`spectralGap (reconnectedArcsMatrix A ω)` under `arcLengthLaw k L` conditioned on `∑ i, ω i = n`
(for $1 \le k \le n$ and $L > 1$). -/
theorem map_spectralGap_cycleCutLaw_eq_map_cond_arcLengthLaw {n k : ℕ} {L : ℝ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) :
    (cycleCutLaw n k).map (fun cfg ↦ spectralGap (reconnectedCycleMatrix A cfg)) =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).map
        (fun ω ↦ spectralGap (reconnectedArcsMatrix A ω)) :=
  map_cycleCutLaw_eq_map_cond_arcLengthLaw_of_reindex
    (fun M ↦ spectralGap M)
    (fun e M ↦ spectralGap_reindex e M) hk hkn hL A

end Papers.arxiv_2307_09949
