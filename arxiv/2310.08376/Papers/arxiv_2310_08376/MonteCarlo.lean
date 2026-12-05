module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v1), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.BackwardForwardDuality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stencil Transition Probabilities and Backward Monte Carlo Algorithm

This module formalizes Section 3.1 (the discrete stencil transition probabilities, backward joint
sampling density `P_{X_n}` and estimator `X_n` of Eqs. `\label{expVal1}`–`\label{AnBwAlgo}`, true
simplex × phase-space normalization and unbiasedness, and Algorithm 3.1 / Figure 3
`\label{algorithm:algoBW}`) of Clemens Etl, Mauro Ballicchia, Mihail
Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic fields*
(`arXiv:2310.08376v1`).

## Main declarations

* `Papers.arxiv_2310_08376.wignerStencilAbsSum`,
  `Papers.arxiv_2310_08376.stencilTransitionProb`,
  `Papers.arxiv_2310_08376.stencilSign`,
  `Papers.arxiv_2310_08376.multiStencilTransitionProb`,
  `Papers.arxiv_2310_08376.sum_stencilTransitionProb`,
  `Papers.arxiv_2310_08376.sum_multiStencilTransitionProb`,
  `Papers.arxiv_2310_08376.multiStencilTransitionProb_mul_weight`
* `Papers.arxiv_2310_08376.bwTimeLengthProd`,
  `Papers.arxiv_2310_08376.integral_bwSimplex_inv_bwTimeLengthProd`,
  `Papers.arxiv_2310_08376.backwardMCDensity`,
  `Papers.arxiv_2310_08376.sum_integral_bwSimplex_backwardMCDensity`,
  `Papers.arxiv_2310_08376.backwardMCEstimator`,
  `Papers.arxiv_2310_08376.concreteBackwardMCEstimator`,
  `Papers.arxiv_2310_08376.backwardMCDensity_mul_backwardMCEstimator`,
  `Papers.arxiv_2310_08376.integral_bwSimplex_backwardMCDensity_mul_concrete`
* `Papers.arxiv_2310_08376.bwPrevTime`,
  `Papers.arxiv_2310_08376.algoBWWeight`,
  `Papers.arxiv_2310_08376.algoBWChainStep`,
  `Papers.arxiv_2310_08376.algoBWTrajectoryFinal`,
  `Papers.arxiv_2310_08376.algoBWTrajectoryFinal_eq_bwScatteredTrajectory`,
  `Papers.arxiv_2310_08376.algoBWStep6_eq_backwardMCEstimator`,
  `Papers.arxiv_2310_08376.algoBWReturn`,
  `Papers.arxiv_2310_08376.algoBWReturn_eq_sum_of_mul`

## Source correspondence

* Section 3.1 (`\label{distribution}`, lines 672–770 of `arXiv:2310.08376v1`).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2310_08376

/-! ### Stencil transition probability and sign decomposition -/

section StencilProbability

/-- Total `ℓ¹` stencil weight `|α| := ∑_{(i, j) ∈ stencilPairs} |α_{i, j}|`. -/
@[irreducible] noncomputable def wignerStencilAbsSum : ℝ :=
  ∑ ij ∈ stencilPairs, |wignerStencilAlpha ij.1 ij.2|

/-- Unfolding equation for `wignerStencilAbsSum`. -/
theorem wignerStencilAbsSum_def :
    wignerStencilAbsSum = ∑ ij ∈ stencilPairs, |wignerStencilAlpha ij.1 ij.2| := by
  rw [wignerStencilAbsSum]

/-- The total absolute stencil weight `|α|` equals `41`. -/
@[simp, grind =]
theorem wignerStencilAbsSum_eq : wignerStencilAbsSum = 41 := by
  rw [wignerStencilAbsSum_def]
  exact sum_abs_wignerStencilAlpha

/-- The total absolute stencil weight `|α|` is strictly positive. -/
theorem wignerStencilAbsSum_pos : 0 < wignerStencilAbsSum := by
  rw [wignerStencilAbsSum_eq]; norm_num

/-- The total absolute stencil weight `|α|` is nonzero. -/
theorem wignerStencilAbsSum_ne_zero : wignerStencilAbsSum ≠ 0 :=
  wignerStencilAbsSum_pos.ne'

/-- Discrete scattering transition probability `P_{i, j} := |α_{i, j}| / |α|`. -/
noncomputable def stencilTransitionProb (i j : Fin 2 → ℤ) : ℝ :=
  |wignerStencilAlpha i j| / wignerStencilAbsSum

/-- Unfolding equation for `stencilTransitionProb`. -/
theorem stencilTransitionProb_def (i j : Fin 2 → ℤ) :
    stencilTransitionProb i j = |wignerStencilAlpha i j| / wignerStencilAbsSum := by rfl

/-- Every stencil transition probability `P_{i, j}` is nonnegative. -/
theorem stencilTransitionProb_nonneg (i j : Fin 2 → ℤ) :
    0 ≤ stencilTransitionProb i j :=
  div_nonneg (abs_nonneg _) wignerStencilAbsSum_pos.le

/-- Every stencil transition probability on `stencilPairs` is at most `1`. -/
theorem stencilTransitionProb_le_one {i j : Fin 2 → ℤ} (hij : (i, j) ∈ stencilPairs) :
    stencilTransitionProb i j ≤ 1 := by
  rw [stencilTransitionProb_def, div_le_one wignerStencilAbsSum_pos, wignerStencilAbsSum_def]
  exact Finset.single_le_sum (f := fun pq : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
    |wignerStencilAlpha pq.1 pq.2|) (fun _ _ ↦ abs_nonneg _) hij

/-- The transition probabilities `P_{i, j}` sum to `1` over `stencilPairs`. -/
@[simp, grind =]
theorem sum_stencilTransitionProb :
    ∑ ij ∈ stencilPairs, stencilTransitionProb ij.1 ij.2 = 1 := by
  simp only [stencilTransitionProb_def, ← Finset.sum_div]
  rw [← wignerStencilAbsSum_def]
  exact div_self wignerStencilAbsSum_ne_zero

/-- Real-valued sign `sign(α_{i, j}) ∈ {-1, 0, 1}` of the stencil coefficient `α_{i, j}`. -/
noncomputable def stencilSign (i j : Fin 2 → ℤ) : ℝ :=
  if 0 < wignerStencilAlpha i j then 1
  else if wignerStencilAlpha i j < 0 then -1
  else 0

/-- Unfolding equation for `stencilSign`. -/
theorem stencilSign_def (i j : Fin 2 → ℤ) :
    stencilSign i j =
      if 0 < wignerStencilAlpha i j then 1
      else if wignerStencilAlpha i j < 0 then -1
      else 0 := by rfl

/-- For any active stencil index with `α_{i, j} ≠ 0`, `|sign(α_{i, j})| = 1`. -/
theorem abs_stencilSign_of_ne_zero {i j : Fin 2 → ℤ} (h : wignerStencilAlpha i j ≠ 0) :
    |stencilSign i j| = 1 := by
  rw [stencilSign_def]
  rcases lt_trichotomy 0 (wignerStencilAlpha i j) with hpos | hzero | hneg
  · simp [hpos]
  · exact False.elim (h hzero.symm)
  · have hnot : ¬ 0 < wignerStencilAlpha i j := not_lt.mpr hneg.le
    simp [hnot, hneg]

/-- Magnitude-sign decomposition `|α_{i, j}| * sign(α_{i, j}) = α_{i, j}`. -/
@[simp, grind =]
theorem abs_mul_stencilSign (i j : Fin 2 → ℤ) :
    |wignerStencilAlpha i j| * stencilSign i j = wignerStencilAlpha i j := by
  rw [stencilSign_def]
  rcases lt_trichotomy 0 (wignerStencilAlpha i j) with hpos | hzero | hneg
  · simp [hpos, abs_of_pos hpos]
  · simp [← hzero]
  · have hnot : ¬ 0 < wignerStencilAlpha i j := not_lt.mpr hneg.le
    simp [hnot, hneg, abs_of_neg hneg]

/-- Single-step importance-sampling identity `P_{i, j} * |α| * sign(α_{i, j}) = α_{i, j}`. -/
theorem stencilTransitionProb_mul_absSum_mul_sign (i j : Fin 2 → ℤ) :
    stencilTransitionProb i j * wignerStencilAbsSum * stencilSign i j =
      wignerStencilAlpha i j := by
  rw [stencilTransitionProb_def, div_mul_cancel₀ _ wignerStencilAbsSum_ne_zero,
    abs_mul_stencilSign]

/-- Product transition probability `∏_{k=1}^n P_{i_k, j_k}` for an `n`-step sequence of scattering
index pairs. -/
noncomputable def multiStencilTransitionProb (n : ℕ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  ∏ k : Fin n, stencilTransitionProb (ij k).1 (ij k).2

/-- Unfolding equation for `multiStencilTransitionProb`. -/
theorem multiStencilTransitionProb_def (n : ℕ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    multiStencilTransitionProb n ij =
      ∏ k : Fin n, stencilTransitionProb (ij k).1 (ij k).2 := by rfl

@[simp, grind =]
theorem multiStencilTransitionProb_zero (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    multiStencilTransitionProb 0 ij = 1 := by
  simp [multiStencilTransitionProb_def]

/-- The `n`-step product transition probability is nonnegative. -/
theorem multiStencilTransitionProb_nonneg (n : ℕ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    0 ≤ multiStencilTransitionProb n ij :=
  Finset.prod_nonneg fun k _ ↦ stencilTransitionProb_nonneg (ij k).1 (ij k).2

/-- The `n`-step product transition probabilities sum to `1` over all `n`-tuples of scattering
indices in `Fintype.piFinset (fun _ : Fin n ↦ stencilPairs)`. -/
@[simp, grind =]
theorem sum_multiStencilTransitionProb (n : ℕ) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      multiStencilTransitionProb n ij = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n ↦ stencilPairs)
    (fun (_ : Fin n) (pq : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ↦ stencilTransitionProb pq.1 pq.2)
  simpa [multiStencilTransitionProb_def, sum_stencilTransitionProb] using h.symm

/-- Multi-step importance-sampling identity: multiplying the product transition probability
`∏_{k=1}^n P_{i_k, j_k}` by `|α|^n ∏_{k=1}^n sign(α_{i_k, j_k})` recovers the exact stencil weight
product `∏_{k=1}^n α_{i_k, j_k}`. -/
theorem multiStencilTransitionProb_mul_weight (n : ℕ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    multiStencilTransitionProb n ij *
        (wignerStencilAbsSum ^ n * ∏ k : Fin n, stencilSign (ij k).1 (ij k).2) =
      ∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2 := by
  have hpow : wignerStencilAbsSum ^ n = ∏ _ : Fin n, wignerStencilAbsSum := by simp
  rw [multiStencilTransitionProb_def, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, stencilTransitionProb_mul_absSum_mul_sign]

end StencilProbability

/-! ### Backward Monte Carlo estimator, simplex normalization, and Algorithm 3.1 unbiasedness -/

section BackwardMonteCarlo

/-- Product of uniform time-interval lengths `T ∏_{i=1}^{n-1} t_i` normalizing the conditional
uniform scattering-time density in the backward Monte Carlo algorithm (`1` when `n = 0`). -/
def bwTimeLengthProd : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | m + 1, T, t => T * ∏ i : Fin m, t (Fin.castSucc i)

@[simp, grind =]
theorem bwTimeLengthProd_zero (T : ℝ) (t : Fin 0 → ℝ) :
    bwTimeLengthProd 0 T t = 1 := by rfl

@[simp, grind =]
theorem bwTimeLengthProd_succ (m : ℕ) (T : ℝ) (t : Fin (m + 1) → ℝ) :
    bwTimeLengthProd (m + 1) T t = T * ∏ i : Fin m, t (Fin.castSucc i) := by rfl

/-- For `n = 1`, `bwTimeLengthProd 1 T t` equals the horizon `T`. -/
theorem bwTimeLengthProd_one (T : ℝ) (t : Fin 1 → ℝ) :
    bwTimeLengthProd 1 T t = T := by
  simp [bwTimeLengthProd_succ]

/-- Inductive peeling identity for `bwTimeLengthProd`: prepending `t₁` yields
`T * bwTimeLengthProd k t₁ τ`. -/
theorem bwTimeLengthProd_cons (k : ℕ) (T t₁ : ℝ) (τ : Fin k → ℝ) :
    bwTimeLengthProd (k + 1) T (Fin.cons t₁ τ) = T * bwTimeLengthProd k t₁ τ := by
  cases k with
  | zero => simp
  | succ m =>
    rw [bwTimeLengthProd_succ, bwTimeLengthProd_succ, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]

/-- For positive horizon `T > 0` and positive scattering times `t_i > 0`, `bwTimeLengthProd n T t`
is strictly positive. -/
theorem bwTimeLengthProd_pos {n : ℕ} {T : ℝ} {t : Fin n → ℝ}
    (hT : 0 < T) (ht : ∀ i : Fin n, 0 < t i) :
    0 < bwTimeLengthProd n T t := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bwTimeLengthProd_succ]
    exact mul_pos hT (Finset.prod_pos fun i _ ↦ ht (Fin.castSucc i))

/-- For nonzero horizon `T ≠ 0` and nonzero scattering times `t_i ≠ 0`, `bwTimeLengthProd n T t`
is nonzero. -/
theorem bwTimeLengthProd_ne_zero {n : ℕ} {T : ℝ} {t : Fin n → ℝ}
    (hT : T ≠ 0) (ht : ∀ i : Fin n, t i ≠ 0) :
    bwTimeLengthProd n T t ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bwTimeLengthProd_succ]
    exact mul_ne_zero hT (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht (Fin.castSucc i))

private lemma continuous_bwTimeLengthProd (n : ℕ) (T : ℝ) :
    Continuous (fun t : Fin n → ℝ ↦ bwTimeLengthProd n T t) := by
  cases n with
  | zero =>
    have heq : (fun t : Fin 0 → ℝ ↦ bwTimeLengthProd 0 T t) = fun _ ↦ 1 := by
      ext t; simp
    rw [heq]; exact continuous_const
  | succ m =>
    have heq : (fun t : Fin (m + 1) → ℝ ↦ bwTimeLengthProd (m + 1) T t) =
        fun t ↦ T * ∏ i : Fin m, t (Fin.castSucc i) := by
      ext t; simp
    rw [heq]
    exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply (Fin.castSucc i))

/-- Tonelli normalization of the conditional uniform scattering-time density
`(T ∏_{i=1}^{n-1} t_i)⁻¹` over the open backward simplex `bwSimplex n 0 T` for `0 < T`. -/
theorem setLIntegral_bwSimplex_inv_bwTimeLengthProd :
    ∀ (n : ℕ) {T : ℝ}, 0 < T →
      (∫⁻ t in bwSimplex n 0 T, ENNReal.ofReal (bwTimeLengthProd n T t)⁻¹) = 1
  | 0, T, hT => by
    have hmeas : Measurable (fun t : Fin 0 → ℝ ↦ ENNReal.ofReal (bwTimeLengthProd 0 T t)⁻¹) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_bwTimeLengthProd 0 T).measurable.inv)
    rw [setLIntegral_bwSimplex_eq 0 hT.le _ hmeas]
    simp
  | k + 1, T, hT => by
    have hmeas : Measurable
        (fun t : Fin (k + 1) → ℝ ↦ ENNReal.ofReal (bwTimeLengthProd (k + 1) T t)⁻¹) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_bwTimeLengthProd (k + 1) T).measurable.inv)
    rw [setLIntegral_bwSimplex_eq (k + 1) hT.le _ hmeas]
    dsimp only
    have hinner : ∀ t₁ ∈ Set.Ioo (0 : ℝ) T,
        (∫⁻ τ in bwSimplex k 0 t₁, ENNReal.ofReal (bwTimeLengthProd (k + 1) T (Fin.cons t₁ τ))⁻¹) =
          ENNReal.ofReal T⁻¹ := fun t₁ ht₁ ↦ by
      have hcongr : ∀ τ ∈ bwSimplex k 0 t₁,
          ENNReal.ofReal (bwTimeLengthProd (k + 1) T (Fin.cons t₁ τ))⁻¹ =
            ENNReal.ofReal T⁻¹ * ENNReal.ofReal (bwTimeLengthProd k t₁ τ)⁻¹ := fun τ _ ↦ by
        rw [bwTimeLengthProd_cons, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hT.le)]
      have hmeas_τ : Measurable
          (fun τ : Fin k → ℝ ↦ ENNReal.ofReal (bwTimeLengthProd k t₁ τ)⁻¹) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_bwTimeLengthProd k t₁).measurable.inv)
      rw [setLIntegral_congr_fun (measurableSet_bwSimplex k 0 t₁) hcongr,
        lintegral_const_mul _ hmeas_τ, setLIntegral_bwSimplex_inv_bwTimeLengthProd k ht₁.1, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne',
      ENNReal.ofReal_one]

/-- Integrability of `(bwTimeLengthProd n T t)⁻¹` on `bwSimplex n 0 T` for `0 < T`. -/
theorem integrableOn_bwSimplex_inv_bwTimeLengthProd (n : ℕ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : Fin n → ℝ ↦ (bwTimeLengthProd n T t)⁻¹) (bwSimplex n 0 T) volume := by
  have haesm : AEStronglyMeasurable (fun t : Fin n → ℝ ↦ (bwTimeLengthProd n T t)⁻¹)
      (volume.restrict (bwSimplex n 0 T)) :=
    ((continuous_bwTimeLengthProd n T).measurable.inv).aestronglyMeasurable
  have hlin : (∫⁻ t in bwSimplex n 0 T, ‖(bwTimeLengthProd n T t)⁻¹‖ₑ) = 1 := by
    have hcongr : ∀ t ∈ bwSimplex n 0 T,
        ‖(bwTimeLengthProd n T t)⁻¹‖ₑ = ENNReal.ofReal (bwTimeLengthProd n T t)⁻¹ := fun t ht ↦ by
      have hpos : 0 ≤ (bwTimeLengthProd n T t)⁻¹ :=
        inv_nonneg.mpr (bwTimeLengthProd_pos hT fun i ↦ ((mem_bwSimplex_iff.mp ht).1 i).1).le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos]
    rw [setLIntegral_congr_fun (measurableSet_bwSimplex n 0 T) hcongr,
      setLIntegral_bwSimplex_inv_bwTimeLengthProd n hT]
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral, hlin]
  exact ENNReal.one_lt_top

/-- Normalization of the conditional uniform scattering-time density over `bwSimplex n 0 T`:
for `0 < T`, `∫ t in bwSimplex n 0 T, (bwTimeLengthProd n T t)⁻¹ = 1`. -/
theorem integral_bwSimplex_inv_bwTimeLengthProd (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ t in bwSimplex n 0 T, (bwTimeLengthProd n T t)⁻¹) = 1 := by
  have hint := integrableOn_bwSimplex_inv_bwTimeLengthProd n hT
  have hnonneg : ∀ᵐ t ∂(volume.restrict (bwSimplex n 0 T)), 0 ≤ (bwTimeLengthProd n T t)⁻¹ :=
    ae_restrict_of_forall_mem (measurableSet_bwSimplex n 0 T) fun t ht ↦
      inv_nonneg.mpr (bwTimeLengthProd_pos hT fun i ↦ ((mem_bwSimplex_iff.mp ht).1 i).1).le
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [setLIntegral_bwSimplex_inv_bwTimeLengthProd n hT, ← ENNReal.ofReal_one] at hofReal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg) zero_le_one).mp hofReal

/-- Joint probability density `P_{X_n}` of the backward Monte Carlo algorithm:
`(∏_{k=1}^n P_{i_k, j_k}) P(p, x) (T ∏_{i=1}^{n-1} t_i)⁻¹`. -/
noncomputable def backwardMCDensity (n : ℕ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  multiStencilTransitionProb n ij * P z * (bwTimeLengthProd n T t)⁻¹

/-- Unfolding equation for `backwardMCDensity`. -/
theorem backwardMCDensity_def (n : ℕ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    backwardMCDensity n P T z t ij =
      multiStencilTransitionProb n ij * P z * (bwTimeLengthProd n T t)⁻¹ := by rfl

/-- The backward Monte Carlo joint density `P_{X_n}` is nonnegative whenever `P(z) ≥ 0`, `T > 0`,
and `t_i > 0`. -/
theorem backwardMCDensity_nonneg {n : ℕ}
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} {T : ℝ}
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {t : Fin n → ℝ}
    (hP : 0 ≤ P z) (hT : 0 < T) (ht : ∀ i : Fin n, 0 < t i)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    0 ≤ backwardMCDensity n P T z t ij :=
  mul_nonneg (mul_nonneg (multiStencilTransitionProb_nonneg n ij) hP)
    (inv_nonneg.mpr (bwTimeLengthProd_pos hT ht).le)

/-- For `L¹` phase-space density `P` and `0 < T`, `backwardMCDensity` is integrable on
`Set.univ ×ˢ bwSimplex n 0 T`. -/
theorem integrableOn_backwardMCDensity (n : ℕ)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hP_int : Integrable P volume)
    {T : ℝ} (hT : 0 < T) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    IntegrableOn (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        backwardMCDensity n P T p.1 p.2 ij)
      (Set.univ ×ˢ bwSimplex n 0 T) volume := by
  have heq : (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        backwardMCDensity n P T p.1 p.2 ij) =
      fun p ↦ (multiStencilTransitionProb n ij * P p.1) * (bwTimeLengthProd n T p.2)⁻¹ := by
    ext p; rw [backwardMCDensity_def]
  rw [IntegrableOn, heq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (hP_int.const_mul (multiStencilTransitionProb n ij)).mul_prod
    (integrableOn_bwSimplex_inv_bwTimeLengthProd n hT)

/-- Phase-space × simplex integral of `backwardMCDensity n P T · · ij` equals
`multiStencilTransitionProb n ij * ∫ z, P z`. -/
theorem integral_bwSimplex_backwardMCDensity (n : ℕ)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} {T : ℝ} (hT : 0 < T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T, backwardMCDensity n P T p.1 p.2 ij) =
      multiStencilTransitionProb n ij * ∫ z, P z := by
  have heq : (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        backwardMCDensity n P T p.1 p.2 ij) =
      fun p ↦ (multiStencilTransitionProb n ij * P p.1) * (bwTimeLengthProd n T p.2)⁻¹ := by
    ext p; rw [backwardMCDensity_def]
  rw [heq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun z ↦ multiStencilTransitionProb n ij * P z)
      (fun t ↦ (bwTimeLengthProd n T t)⁻¹) Set.univ (bwSimplex n 0 T),
    setIntegral_univ, integral_const_mul, integral_bwSimplex_inv_bwTimeLengthProd n hT, mul_one]

/-- True probability normalization of `backwardMCDensity` over `Set.univ ×ˢ bwSimplex n 0 T` and all
stencil tuples: when `∫ z, P z = 1` and `0 < T`, the summed integral equals `1`. -/
theorem sum_integral_bwSimplex_backwardMCDensity (n : ℕ)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hP_one : ∫ z, P z = 1) {T : ℝ} (hT : 0 < T) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        ∫ p in Set.univ ×ˢ bwSimplex n 0 T, backwardMCDensity n P T p.1 p.2 ij = 1 := by
  simp_rw [integral_bwSimplex_backwardMCDensity n hT, hP_one, mul_one,
    sum_multiStencilTransitionProb]

/-- Joint phase-space × simplex integral of the stencil-summed backward density `∑ ij, P_{X_n}`
equals `1` for normalized `L¹` phase-space density `P` and `0 < T`. -/
theorem integral_bwSimplex_sum_backwardMCDensity (n : ℕ)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hP_int : Integrable P volume)
    (hP_one : ∫ z, P z = 1) {T : ℝ} (hT : 0 < T) :
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij) = 1 := by
  rw [integral_finsetSum _ fun ij _ ↦ integrableOn_backwardMCDensity n hP_int hT ij]
  exact sum_integral_bwSimplex_backwardMCDensity n hP_one hT

/-- Backward Monte Carlo estimator random variable `X_n` (`\label{AnBwAlgo}`, Section 3.1):
`γ^n |α|^n e^{-T γ} (A(p, x, T) / P(p, x)) (T ∏_{i=1}^{n-1} t_i) (∏_{k=1}^n sign(α_{i_k, j_k}))`
multiplied by `f_{w_0}(z_0(p, x, t, ij))`. -/
noncomputable def backwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  γ ^ n * wignerStencilAbsSum ^ n * Real.exp (-T * γ) * (A z T / P z) *
    bwTimeLengthProd n T t * (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) *
    fw₀ (z₀ z t ij)

/-- Unfolding equation for `backwardMCEstimator`. -/
theorem backwardMCEstimator_def (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    backwardMCEstimator n γ T A P fw₀ z₀ z t ij =
      γ ^ n * wignerStencilAbsSum ^ n * Real.exp (-T * γ) * (A z T / P z) *
        bwTimeLengthProd n T t * (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) *
        fw₀ (z₀ z t ij) := by rfl

/-- Backward Monte Carlo estimator `X_n` specialized to the concrete piecewise-Newtonian
trajectory endpoint `bwScatteredTrajectory Φ ΔP ΔX T z t ij 0`. -/
noncomputable def concreteBackwardMCEstimator {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  backwardMCEstimator n γ T A P fw₀
    (fun z' t' ij' ↦ bwScatteredTrajectory Φ ΔP ΔX T z' t' ij' 0) z t ij

/-- Unfolding equation for `concreteBackwardMCEstimator`. -/
theorem concreteBackwardMCEstimator_def {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ z t ij =
      backwardMCEstimator n γ T A P fw₀
        (fun z' t' ij' ↦ bwScatteredTrajectory Φ ΔP ΔX T z' t' ij' 0) z t ij := by rfl

/-- Pointwise unbiasedness of the backward Monte Carlo estimator: whenever `P(z) ≠ 0` and
`bwTimeLengthProd n T t ≠ 0`, `P_{X_n} X_n` equals the exact `n`-th backward resolvent integrand
`γ^n e^{-T γ} A(p, x, T) (∏_{k=1}^n α_{i_k, j_k}) f_{w_0}(z_0(p, x, t, ij))`. -/
theorem backwardMCDensity_mul_backwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {t : Fin n → ℝ}
    (hP : P z ≠ 0) (hL : bwTimeLengthProd n T t ≠ 0)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    backwardMCDensity n P T z t ij *
        backwardMCEstimator n γ T A P fw₀ z₀ z t ij =
      γ ^ n * Real.exp (-T * γ) * A z T *
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (z₀ z t ij) := by
  rw [backwardMCDensity_def, backwardMCEstimator_def]
  have h1 : P z * (A z T / P z) = A z T := mul_div_cancel₀ (A z T) hP
  have h2 : (bwTimeLengthProd n T t)⁻¹ * bwTimeLengthProd n T t = 1 := inv_mul_cancel₀ hL
  calc
    multiStencilTransitionProb n ij * P z * (bwTimeLengthProd n T t)⁻¹ *
        (γ ^ n * wignerStencilAbsSum ^ n * Real.exp (-T * γ) * (A z T / P z) *
          bwTimeLengthProd n T t * (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) *
          fw₀ (z₀ z t ij))
      = γ ^ n * Real.exp (-T * γ) * (P z * (A z T / P z)) *
          ((bwTimeLengthProd n T t)⁻¹ * bwTimeLengthProd n T t) *
          (multiStencilTransitionProb n ij *
            (wignerStencilAbsSum ^ n * ∏ k : Fin n, stencilSign (ij k).1 (ij k).2)) *
          fw₀ (z₀ z t ij) := by ring
    _ = γ ^ n * Real.exp (-T * γ) * A z T *
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          fw₀ (z₀ z t ij) := by
        rw [h1, h2, multiStencilTransitionProb_mul_weight]; ring

/-- Summing `P_{X_n} X_n` over all `n`-step stencil index tuples recovers the exact discrete sum in
Eq. `\label{An}` and Eq. `\label{expVal1}`. -/
theorem sum_backwardMCDensity_mul_backwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {t : Fin n → ℝ}
    (hP : P z ≠ 0) (hL : bwTimeLengthProd n T t ≠ 0) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        backwardMCDensity n P T z t ij *
          backwardMCEstimator n γ T A P fw₀ z₀ z t ij =
      γ ^ n * Real.exp (-T * γ) * A z T *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (z₀ z t ij) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [backwardMCDensity_mul_backwardMCEstimator n γ T A P fw₀ z₀ hP hL ij, mul_assoc]

/-- Integral expectation identity: integrating `∑ ij, P_{X_n} X_n` over any
measure `μ` supported where `P(z) ≠ 0` and `bwTimeLengthProd n T t ≠ 0` yields the integral of the
`n`-th backward resolvent integrand. -/
theorem integral_sum_backwardMCDensity_mul_backwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ)))
    (hsupp : ∀ᵐ p ∂μ, P p.1 ≠ 0 ∧ bwTimeLengthProd n T p.2 ≠ 0) :
    (∫ p, (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        backwardMCDensity n P T p.1 p.2 ij *
          backwardMCEstimator n γ T A P fw₀ z₀ p.1 p.2 ij) ∂μ) =
      ∫ p, (γ ^ n * Real.exp (-T * γ) * A p.1 T *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (z₀ p.1 p.2 ij)) ∂μ :=
  integral_congr_ae (hsupp.mono fun _ hp ↦
    sum_backwardMCDensity_mul_backwardMCEstimator n γ T A P fw₀ z₀ hp.1 hp.2)

private lemma continuous_singleScatterEquiv_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      singleScatterEquiv Φ ΔP ΔX q.1 i j q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * ΔP)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * ΔX)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 (phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ (singleScatterEquiv_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX q.2 ij q.1)
  | 0, _ => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv_mc hflow ΔP ΔX k (fun j ↦ ij (Fin.castSucc j))
    have hprev' : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX (fun j : Fin k ↦ q.2 (Fin.castSucc j))
          (fun j : Fin k ↦ ij (Fin.castSucc j)) q.1) :=
      hprev.comp (continuous_fst.prodMk (continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp continuous_snd))
    have htime : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hcomp := (continuous_singleScatterEquiv_mc hflow ΔP ΔX
      (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (htime.prodMk hprev')
    refine hcomp.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_succ]

private lemma continuous_scatteredFlowEquiv_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1) := by
  have hinit : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow 0 T q.1) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
  have hcomp := (continuous_bwScatterChainEquiv_mc hflow ΔP ΔX n ij).comp
    (hinit.prodMk continuous_snd)
  refine hcomp.congr fun q ↦ ?_
  dsimp only [Function.comp_def]
  rw [scatteredFlowEquiv_def, Equiv.trans_apply, Φ.flowEquiv_apply]

private lemma continuous_singleScatterEquiv_symm_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (singleScatterEquiv Φ ΔP ΔX q.1 i j).symm q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  exact hfin.congr fun q ↦ (singleScatterEquiv_symm_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_symm_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (k : ℕ) (pq : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin k → ℝ) ↦
        (bwScatterChainEquiv Φ ΔP ΔX q.2 pq).symm q.1)
  | 0, _ => continuous_fst.congr fun q ↦ by simp [bwScatterChainEquiv_zero]
  | r + 1, pq => by
    have hprev := continuous_bwScatterChainEquiv_symm_mc hflow ΔP ΔX r
      (fun j ↦ pq (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (r + 1) → ℝ) ↦
        q.2 (Fin.last r)) :=
      (continuous_apply (Fin.last r)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (r + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last r))
          (pq (Fin.last r)).1 (pq (Fin.last r)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm_mc hflow ΔP ΔX
        (pq (Fin.last r)).1 (pq (Fin.last r)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_symm_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_bwScatterChainEquiv_symm_mc hflow ΔP ΔX n ij)))
  exact hfin.congr fun q ↦ by
    rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

private lemma integrableOn_scattered_bwSimplex_mc {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C)
    (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1))
      (volume.prod (volume.restrict (bwSimplex n 0 T))) := by
  have hcont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)) :=
    (hA_cont.comp continuous_fst).mul
      (hfw₀_cont.comp (continuous_scatteredFlowEquiv_mc hflow ΔP ΔX T n ij))
  have hint_slice : ∀ t : Fin n → ℝ,
      Integrable (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume := fun t ↦ by
    have hcomp : Integrable (fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume := by
      let me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
        { toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
          measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
          measurable_invFun :=
            (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable }
      have hcoe : (me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
          scatteredFlowEquiv Φ ΔP ΔX T t ij := rfl
      have hemb : MeasurableEmbedding (scatteredFlowEquiv Φ ΔP ΔX T t ij) :=
        hcoe ▸ me.measurableEmbedding
      exact ((measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).integrable_comp_emb
        hemb).mpr hfw₀_int
    refine hcomp.norm.const_mul (max C 0) |>.mono'
      ((hA_cont.mul (hfw₀_cont.comp
        ((continuous_scatteredFlowEquiv_mc hflow ΔP ΔX T n ij).comp
          (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hint_slice, ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have : Fact (volume (bwSimplex n 0 T) < ⊤) := ⟨volume_bwSimplex_lt_top n 0 T⟩
  have hbound : ∀ t : Fin n → ℝ,
      ∫ z, ‖A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ ≤
        max C 0 * ∫ z₀, ‖fw₀ z₀‖ := fun t ↦ by
    have heq_norm : (∫ z, ‖A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) ≤
        ∫ z, max C 0 * ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := by
      refine integral_mono (hint_slice t).norm ?_ fun z ↦ ?_
      · let me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
          { toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
            measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
            measurable_invFun :=
              (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable }
        have hcoe : (me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
            scatteredFlowEquiv Φ ΔP ΔX T t ij := rfl
        have hemb : MeasurableEmbedding (scatteredFlowEquiv Φ ΔP ΔX T t ij) :=
          hcoe ▸ me.measurableEmbedding
        exact (((measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).integrable_comp_emb
          hemb).mpr hfw₀_int).norm.const_mul (max C 0)
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _) hC0
    have hinv : (∫ z, max C 0 * ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) =
        max C 0 * ∫ z₀, ‖fw₀ z₀‖ := by
      rw [integral_const_mul,
        integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij (fun z₀ ↦ ‖fw₀ z₀‖)]
    exact heq_norm.trans_eq hinv
  exact Integrable.of_mem_Icc 0 (max C 0 * ∫ z₀, ‖fw₀ z₀‖)
    hcont.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable.aemeasurable
    (Filter.Eventually.of_forall fun t ↦ ⟨integral_nonneg fun _ ↦ norm_nonneg _, hbound t⟩)

/-- **True Unbiasedness of the Backward Monte Carlo Estimator**: integrating `∑ ij, P_{X_n} X_n`
against Lebesgue measure over
`Set.univ ×ˢ bwSimplex n 0 T` for `0 < T`, jointly continuous volume-preserving `Φ`, bounded
continuous `A (·) T`, continuous `L¹` initial Wigner function `fw₀`, and a.e. nonzero sampling
density `P` equals the exact `n`-th backward observable resolvent contribution
`bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n`. -/
theorem integral_bwSimplex_backwardMCDensity_mul_concrete
    {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 < T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C)
    (hP : ∀ᵐ z ∂volume, P z ≠ 0) (n : ℕ) :
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij *
            concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ p.1 p.2 ij) =
      bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  let μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ)) :=
    (volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))).prod (volume.restrict (bwSimplex n 0 T))
  have hμ_eq : (volume : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ))).restrict
      (Set.univ ×ˢ bwSimplex n 0 T) = μ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hP_ae : ∀ᵐ p ∂μ, P p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae hP
  have hmem_ae : ∀ᵐ p ∂μ, p.2 ∈ bwSimplex n 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_bwSimplex n 0 T))
  have hsupp : ∀ᵐ p ∂μ, P p.1 ≠ 0 ∧ bwTimeLengthProd n T p.2 ≠ 0 := by
    filter_upwards [hP_ae, hmem_ae] with p hp hmem
    exact ⟨hp, (bwTimeLengthProd_pos hT fun i ↦ ((mem_bwSimplex_iff.mp hmem).1 i).1).ne'⟩
  let S_obs : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) → ℝ := fun q ↦
    γ ^ n * Real.exp (-T * γ) * A q.1 T *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)
  let S_phase : (Fin n → ℝ) → ℝ := fun t ↦
    γ ^ n * Real.exp (-T * γ) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z, A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)
  have hcongr_obs : (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij *
            concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ p.1 p.2 ij) =
      ∫ p, S_obs p ∂μ := by
    rw [hμ_eq]
    refine integral_congr_ae ?_
    filter_upwards [hsupp, hmem_ae] with p hp hmem
    have hsum := sum_backwardMCDensity_mul_backwardMCEstimator n γ T A P fw₀
      (fun z' t' ij' ↦ bwScatteredTrajectory Φ ΔP ΔX T z' t' ij' 0) hp.1 hp.2
    have hmem' := mem_bwSimplex_iff.mp hmem
    simp_rw [concreteBackwardMCEstimator_def]
    rw [hsum]
    dsimp only [S_obs]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T p.1 hmem'.2
      (fun k ↦ (hmem'.1 k).1.le) ij]
  have hS_obs_int : Integrable S_obs μ := by
    have hpoint : S_obs = fun q ↦ γ ^ n * Real.exp (-T * γ) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            (A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)) := by
      ext q; dsimp only [S_obs]; rw [mul_assoc (γ ^ n * Real.exp (-T * γ)), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ij _ ↦ by ring
    rw [hpoint]
    refine Integrable.const_mul (integrable_finsetSum _ fun ij _ ↦ ?_) _
    exact (integrableOn_scattered_bwSimplex_mc hflow hΦ ΔP ΔX T hA_cont hfw₀_cont hfw₀_int
      hA_bd n ij).const_mul _
  have hphase_eq : ∀ t : Fin n → ℝ, (∫ z, S_obs (z, t)) = S_phase t := fun t ↦ by
    dsimp only [S_obs, S_phase]
    have hpt : (fun z ↦ γ ^ n * Real.exp (-T * γ) * A z T *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
        fun z ↦ γ ^ n * Real.exp (-T * γ) *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              (A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) := by
      ext z; rw [mul_assoc (γ ^ n * Real.exp (-T * γ)), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ij _ ↦ by ring
    rw [hpt, integral_const_mul, integral_finsetSum]
    · congr 1; exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
    · intro ij _
      have hint_z : Integrable (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z))
          volume := by
        let me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
          { toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
            measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
            measurable_invFun :=
              (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable }
        have hcoe : (me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
            scatteredFlowEquiv Φ ΔP ΔX T t ij := rfl
        have hemb : MeasurableEmbedding (scatteredFlowEquiv Φ ΔP ΔX T t ij) :=
          hcoe ▸ me.measurableEmbedding
        have hcomp := ((measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).integrable_comp_emb
          hemb).mpr hfw₀_int
        refine hcomp.norm.const_mul (max C 0) |>.mono'
          ((hA_cont.mul (hfw₀_cont.comp
            ((continuous_scatteredFlowEquiv_mc hflow ΔP ΔX T n ij).comp
              (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0)
      exact hint_z.const_mul _
  have hS_phase_cont : Continuous S_phase := by
    dsimp only [S_phase]
    refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
    have heq : (fun t : Fin n → ℝ ↦ ∫ z, A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
        fun t : Fin n → ℝ ↦ ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T := by
      ext t
      have hpt : (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
          fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z) *
            A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm
              (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) T := by
        ext z; rw [Equiv.symm_apply_apply, mul_comm]
      rw [hpt]
      exact integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij
        (fun z₀ ↦ fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T)
    rw [heq]
    refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
      (fun t ↦ (hfw₀_int.aestronglyMeasurable.mul
        (hA_cont.comp ((continuous_scatteredFlowEquiv_symm_mc hflow ΔP ΔX T n ij).comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable))
      (fun t ↦ Filter.Eventually.of_forall fun z₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0))
      (hfw₀_int.norm.const_mul (max C 0))
      (Filter.Eventually.of_forall fun z₀ ↦ continuous_const.mul (hA_cont.comp
        ((continuous_scatteredFlowEquiv_symm_mc hflow ΔP ΔX T n ij).comp
          (continuous_const.prodMk continuous_id))))
  have hbw_eq : ∀ t ∈ bwSimplex n 0 T,
      S_phase t = bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t := fun t ht ↦ by
    dsimp only [S_phase]
    rw [bwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmem := mem_bwSimplex_iff.mp ht
    dsimp only
    rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hmem.2
      (fun k ↦ (hmem.1 k).1.le) ij]
  calc
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij *
            concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ p.1 p.2 ij)
      = ∫ p, S_obs p ∂μ := hcongr_obs
    _ = ∫ t in bwSimplex n 0 T, ∫ z, S_obs (z, t) := integral_prod_symm S_obs hS_obs_int
    _ = ∫ t in bwSimplex n 0 T, S_phase t := by
          refine integral_congr_ae (Filter.Eventually.of_forall hphase_eq)
    _ = iteratedBwTimeIntegralFrom n 0 T S_phase :=
          setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT.le S_phase hS_phase_cont
    _ = iteratedBwTimeIntegralFrom n 0 T
          (bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n) := by
          rw [iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual_mc n hT.le hbw_eq]
    _ = bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
          rw [bwObservableResolventTerm_def, iteratedBwTimeIntegral_def]
where
  iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual_mc :
      ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
        (∀ t ∈ bwSimplex k a b, f t = g t) →
        iteratedBwTimeIntegralFrom k a b f = iteratedBwTimeIntegralFrom k a b g
    | 0, _, _, _, _, _, h => by
      rw [iteratedBwTimeIntegralFrom_zero, iteratedBwTimeIntegralFrom_zero]
      exact h Fin.elim0 (mem_bwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
    | m + 1, f, g, a, b, hab, h => by
      rw [iteratedBwTimeIntegralFrom_succ, iteratedBwTimeIntegralFrom_succ,
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
      refine iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual_mc m
        (f := fun τ ↦ f (Fin.cons t₁ τ)) (g := fun τ ↦ g (Fin.cons t₁ τ)) ht₁.1.le fun τ hτ ↦ ?_
      have hmem := mem_bwSimplex_iff.mp hτ
      refine h (Fin.cons t₁ τ) (mem_bwSimplex_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩)
      · cases k using Fin.cases with
        | zero => exact ht₁
        | succ l => exact ⟨(hmem.1 l).1, (hmem.1 l).2.trans ht₁.2⟩
      · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
        · cases j' using Fin.cases with
          | zero => exact (lt_irrefl 0 h').elim
          | succ l => simpa using (hmem.1 l).2
        · cases j' using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ h').elim
          | succ l => simpa using hmem.2 (Fin.succ_lt_succ_iff.mp h')

/-- Connection between backward Monte Carlo expectation and the `n`-th Wigner observable term
`wignerObservableTerm (bwWignerResolventTerm Φ ΔP ΔX γ fw₀) A n T`. -/
theorem integral_bwSimplex_backwardMCDensity_mul_concrete_eq_wignerObs
    {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 < T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C)
    (hP : ∀ᵐ z ∂volume, P z ≠ 0) (n : ℕ) :
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij *
            concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ p.1 p.2 ij) =
      wignerObservableTerm (bwWignerResolventTerm Φ ΔP ΔX γ fw₀) A n T := by
  rw [integral_bwSimplex_backwardMCDensity_mul_concrete
    hflow hΦ ΔP ΔX γ hT hA_cont hfw₀_cont hfw₀_int hA_bd hP n,
    wignerObservableTerm_bwWignerResolventTerm_eq
    hflow hΦ ΔP ΔX γ hT.le hA_cont hfw₀_cont hfw₀_int hA_bd n]

/-- Previous scattering time `t_{k-1}` in Algorithm 3.1 Step 4 (with `t_0 = T` at `k = 0`). -/
def bwPrevTime {n : ℕ} (T : ℝ) (t : Fin n → ℝ) (k : Fin n) : ℝ :=
  if h : k.1 = 0 then T else t ⟨k.1 - 1, by omega⟩

@[simp, grind =]
theorem bwPrevTime_zero {m : ℕ} (T : ℝ) (t : Fin (m + 1) → ℝ) :
    bwPrevTime T t 0 = T := by
  simp [bwPrevTime]

@[simp, grind =]
theorem bwPrevTime_succ {m : ℕ} (T : ℝ) (t : Fin (m + 1) → ℝ) (i : Fin m) :
    bwPrevTime T t i.succ = t (Fin.castSucc i) := by
  simp [bwPrevTime]; rfl

/-- The product of `bwPrevTime T t k` over `k : Fin n` equals `bwTimeLengthProd n T t`. -/
theorem prod_bwPrevTime (n : ℕ) (T : ℝ) (t : Fin n → ℝ) :
    ∏ k : Fin n, bwPrevTime T t k = bwTimeLengthProd n T t := by
  cases n with
  | zero => simp
  | succ m => simp [Fin.prod_univ_succ]

/-- Cumulative scattering weight `s` produced by Algorithm 3.1 Step 4 after `n` updates
`s ← s · γ t_{i-1} |α| sign(α_{i, j})` starting from `s = 1` and `t_0 = T`. -/
noncomputable def algoBWWeight (n : ℕ) (γ T : ℝ) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  ∏ k : Fin n, (γ * bwPrevTime T t k * wignerStencilAbsSum * stencilSign (ij k).1 (ij k).2)

/-- Unfolding equation for `algoBWWeight`. -/
theorem algoBWWeight_def (n : ℕ) (γ T : ℝ) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoBWWeight n γ T t ij =
      ∏ k : Fin n,
        (γ * bwPrevTime T t k * wignerStencilAbsSum * stencilSign (ij k).1 (ij k).2) := by rfl

/-- Closed-form factorization of the Algorithm 3.1 weight `s` after `n` scattering events. -/
theorem algoBWWeight_eq (n : ℕ) (γ T : ℝ) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoBWWeight n γ T t ij =
      γ ^ n * wignerStencilAbsSum ^ n * bwTimeLengthProd n T t *
        ∏ k : Fin n, stencilSign (ij k).1 (ij k).2 := by
  rw [algoBWWeight_def]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_bwPrevTime]
  ring

/-- Iterative state trace `(s, (p, x), t_cur)` of Steps 3–4 of Algorithm 3.1 and Figure 3:
starting from `(1, z, T)`, each step
follows `bwFlow` from `t_cur` to `t_k`, updates `s ← s · γ t_cur |α| sign(α_{i_k, j_k})`, and
shifts `(p, x)` by `(i_k ΔP, j_k ΔX)`. -/
noncomputable def algoBWChainStep {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ
  | 0, _, _ => (1, z, T)
  | k + 1, t, ij =>
    let st := algoBWChainStep Φ ΔP ΔX γ T z
      (fun j : Fin k ↦ t (Fin.castSucc j)) (fun j : Fin k ↦ ij (Fin.castSucc j))
    let z_mid := bwFlow Φ (t (Fin.last k)) st.2.1.1 st.2.1.2 st.2.2
    let s_next := st.1 *
      (γ * st.2.2 * wignerStencilAbsSum * stencilSign (ij (Fin.last k)).1 (ij (Fin.last k)).2)
    let z_next :=
      (phaseShift1D ΔP z_mid.1 (ij (Fin.last k)).1,
       phaseShift1D ΔX z_mid.2 (ij (Fin.last k)).2)
    (s_next, z_next, t (Fin.last k))

/-- Final phase-space point `(p_n(0), x_n(0))` produced by Algorithm 3.1 Step 5 after following the
trajectory backward from `t_n` to `0`. -/
noncomputable def algoBWTrajectoryFinal {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let st := algoBWChainStep Φ ΔP ΔX γ T z t ij
  bwFlow Φ 0 st.2.1.1 st.2.1.2 st.2.2

private lemma algoBWChainStep_time {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (k : ℕ) (t : Fin (k + 1) → ℝ) (ij : Fin (k + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (algoBWChainStep Φ ΔP ΔX γ T z
        (fun j : Fin k ↦ t (Fin.castSucc j)) (fun j : Fin k ↦ ij (Fin.castSucc j))).2.2 =
      bwPrevTime T t (Fin.last k) := by
  cases k with
  | zero => simp [algoBWChainStep]
  | succ r =>
    simp only [algoBWChainStep]
    rw [show Fin.last (r + 1) = (Fin.last r).succ from rfl, bwPrevTime_succ]

private lemma bwPrevTime_castSucc {k : ℕ} (T : ℝ) (t : Fin (k + 1) → ℝ) (j : Fin k) :
    bwPrevTime T (fun l ↦ t (Fin.castSucc l)) j = bwPrevTime T t (Fin.castSucc j) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ r =>
    cases j using Fin.cases with
    | zero => simp [bwPrevTime]
    | succ m =>
      rw [Fin.castSucc_succ, bwPrevTime_succ, bwPrevTime_succ]

/-- The cumulative weight tracked by `algoBWChainStep` equals `algoBWWeight`. -/
theorem algoBWChainStep_fst_eq_algoBWWeight {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ∀ (n : ℕ) (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (algoBWChainStep Φ ΔP ΔX γ T z t ij).1 = algoBWWeight n γ T t ij
  | 0, _, _ => by simp [algoBWChainStep, algoBWWeight]
  | k + 1, t, ij => by
    dsimp only [algoBWChainStep]
    rw [algoBWChainStep_fst_eq_algoBWWeight Φ ΔP ΔX γ T z k, algoBWChainStep_time]
    conv_rhs => rw [algoBWWeight_def, Fin.prod_univ_castSucc]
    rw [algoBWWeight_def]
    simp_rw [bwPrevTime_castSucc]

private lemma algoBWChainStep_snd_invariant {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ∀ (n : ℕ) (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      StrictAnti t → (∀ i : Fin n, t i < T) →
      ∀ t' : ℝ, (∀ i : Fin n, t' ≤ t i) →
        bwFlow Φ t' (algoBWChainStep Φ ΔP ΔX γ T z t ij).2.1.1
          (algoBWChainStep Φ ΔP ΔX γ T z t ij).2.1.2
          (algoBWChainStep Φ ΔP ΔX γ T z t ij).2.2 =
          bwScatteredTrajectory Φ ΔP ΔX T z t ij t'
  | 0, _, _, _, _, t', _ => by simp [algoBWChainStep]
  | k + 1, t, ij, hanti, hT, t', ht' => by
    have hanti_pre : StrictAnti (fun j : Fin k ↦ t (Fin.castSucc j)) :=
      fun _ _ h ↦ hanti (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hT_pre : ∀ j : Fin k, t (Fin.castSucc j) < T := fun j ↦ hT (Fin.castSucc j)
    have hprev_le : ∀ j : Fin k, t (Fin.last k) ≤ t (Fin.castSucc j) :=
      fun j ↦ (hanti (Fin.castSucc_lt_last j)).le
    have hih := algoBWChainStep_snd_invariant Φ ΔP ΔX γ T z k
      (fun j ↦ t (Fin.castSucc j)) (fun j ↦ ij (Fin.castSucc j)) hanti_pre hT_pre
      (t (Fin.last k)) hprev_le
    dsimp only [algoBWChainStep]
    rw [hih, bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z t ij (ht' (Fin.last k))]

/-- For any backward time sample `t` with `0 ≤ t i < T` and `StrictAnti t` (in particular for
`t ∈ bwSimplex n 0 T`), Algorithm 3.1 Steps 3–5 end at `bwScatteredTrajectory Φ ΔP ΔX T z t ij 0`.
-/
theorem algoBWTrajectoryFinal_eq_bwScatteredTrajectory {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (hanti : StrictAnti t) (hT : ∀ i : Fin n, t i < T) (h0 : ∀ i : Fin n, 0 ≤ t i) :
    algoBWTrajectoryFinal Φ ΔP ΔX γ T z t ij =
      bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 :=
  algoBWChainStep_snd_invariant Φ ΔP ΔX γ T z n t ij hanti hT 0 h0

/-- Algorithm 3.1 Step 6 identity: the single-trajectory contribution
`s e^{-T γ} f_{w_0}(p_n(0), x_n(0)) A(p_T, x_T, T) / P(p_T, x_T)` equals `backwardMCEstimator`. -/
theorem algoBWStep6_eq_backwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoBWWeight n γ T t ij * Real.exp (-T * γ) * fw₀ (z₀ z t ij) * (A z T / P z) =
      backwardMCEstimator n γ T A P fw₀ z₀ z t ij := by
  rw [algoBWWeight_eq, backwardMCEstimator_def]; ring

/-- End-to-end Algorithm 3.1 Step 6 identity connecting the loop state `algoBWChainStep` and
`algoBWTrajectoryFinal` directly to `concreteBackwardMCEstimator` on `bwSimplex n 0 T`. -/
theorem algoBWStep6_concrete_eq {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ bwSimplex n 0 T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (algoBWChainStep Φ ΔP ΔX γ T z t ij).1 * Real.exp (-T * γ) *
        fw₀ (algoBWTrajectoryFinal Φ ΔP ΔX γ T z t ij) * (A z T / P z) =
      concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ z t ij := by
  have hmem := mem_bwSimplex_iff.mp ht
  rw [algoBWChainStep_fst_eq_algoBWWeight,
    algoBWTrajectoryFinal_eq_bwScatteredTrajectory Φ ΔP ΔX γ T z t ij hmem.2
      (fun k ↦ (hmem.1 k).2) (fun k ↦ (hmem.1 k).1.le),
    concreteBackwardMCEstimator_def]
  exact algoBWStep6_eq_backwardMCEstimator n γ T A P fw₀
    (fun z' t' ij' ↦ bwScatteredTrajectory Φ ΔP ΔX T z' t' ij' 0) z t ij

/-- Algorithm 3.1 Step 8 return estimator `∑_{n=0}^N A_n / N_n` combining the accumulated
order-`n` trajectory sums `A_n` divided by the trajectory counts `N_n`. -/
noncomputable def algoBWReturn (N : ℕ) (A_sum : Fin (N + 1) → ℝ)
    (N_traj : Fin (N + 1) → ℕ) : ℝ :=
  ∑ n : Fin (N + 1), A_sum n / (N_traj n : ℝ)

/-- Unfolding equation for `algoBWReturn`. -/
theorem algoBWReturn_def (N : ℕ) (A_sum : Fin (N + 1) → ℝ)
    (N_traj : Fin (N + 1) → ℕ) :
    algoBWReturn N A_sum N_traj = ∑ n : Fin (N + 1), A_sum n / (N_traj n : ℝ) := by rfl

/-- Unbiasedness of Algorithm 3.1 Step 8: if each order-`n` accumulator `A_sum n` has expectation
`(N_traj n : ℝ) * An n` across `N_traj n > 0` independent sample trajectories, then the Step 8
return value equals the truncated Liouville–Neumann series `∑_{n=0}^N ⟨A⟩_n(T)`. -/
theorem algoBWReturn_eq_sum_of_mul (N : ℕ) (An : Fin (N + 1) → ℝ)
    (A_sum : Fin (N + 1) → ℝ) (N_traj : Fin (N + 1) → ℕ)
    (hN : ∀ n : Fin (N + 1), N_traj n ≠ 0)
    (hA : ∀ n : Fin (N + 1), A_sum n = (N_traj n : ℝ) * An n) :
    algoBWReturn N A_sum N_traj = ∑ n : Fin (N + 1), An n := by
  rw [algoBWReturn_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hA n, mul_div_cancel_left₀ (An n) (Nat.cast_ne_zero.mpr (hN n))]

end BackwardMonteCarlo

end Papers.arxiv_2310_08376
