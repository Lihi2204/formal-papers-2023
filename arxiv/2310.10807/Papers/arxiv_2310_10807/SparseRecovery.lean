module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2310_10807/README.md. -/

public import PaperLib.Probability.Concentration.FoldedGaussian
public import PaperLib.Probability.Concentration.GaussianLinearForm
public import Papers.arxiv_2310_10807.Defs
public import Papers.arxiv_2310_10807.GeneralLoss

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Robust Regression, Square-Root Lasso, and Sparse Recovery Bounds

Formalization of Section 5 and Appendix D (`sec:robust-regression-and-sqrtlasso`,
`sec:sparse-recovery`) of `arXiv:2310.10807v1`, proved under standard Lean axioms.

Main results: row/column robust regression (`robustRisk_rowDisturbanceSet_eq`,
`isMinOn_robustRisk_rowDisturbanceSet_iff`, `robustRisk_colDisturbanceSet_eq`,
`robustRisk_colDisturbanceSet_eq_sqrtLassoRisk`, `isMinOn_robustRisk_colDisturbanceSet_iff`),
quadratic inequality (`zero_le_sq_add_four_mul`, `sq_le_sq_add_two_mul_of_sq_le_mul_add`),
fixed-design slow rates (`l1Coord_le_eight_mul_of_isMinOn_advRisk`, `pred_error_slowrate_adv`,
`pred_error_slowrate_adv_strict`, `pred_error_slowrate_lasso`, `pred_error_slowrate_lasso_strict`,
`deltaBar_lt_deltaStar_of_large_noise`, `exists_isMinOn_advRisk_lInf`), high-dimensional
analysis (`highDim_lInf_X_transpose_noise_probReal`, `highDim_empirical_l1_noise_probReal`,
`highDim_pivotal_cond_probReal`, `highDim_pivotal_adv_slowrate_probReal`), and witnesses
(`sparseRecovery_finTwo_witness`, `sparseRecovery_stdNormal_witness`). -/

public section

noncomputable section

namespace Papers.arxiv_2310_10807

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open Seminorm (l1Coord l2Coord lInfCoord coordDual_lInfCoord isDefinite_l1Coord isDefinite_l2Coord
  isDefinite_lInfCoord l1Coord_apply l2Coord_apply l2Coord_sq lInfCoord_le_iff lInfCoord_eq_sup'
  l1Coord_le_sqrt_card_mul_l2Coord abs_dotProduct_le_mul_coordDual
  abs_dotProduct_le_l1Coord_mul_lInfCoord abs_dotProduct_le_lInfCoord_mul_l1Coord
  exists_dotProduct_eq_coordDual isCompact_closedBall_of_isDefinite)
open scoped NNReal

/-! ### Private helper lemmas -/

private lemma seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (ν : Seminorm ℝ E) (s : Finset ι) (f : ι → E) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

private lemma l1Coord_convex_comb_le {p : Type*} [Fintype p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (u v : p → ℝ) :
    l1Coord p ((1 - t) • u + t • v) ≤ l1Coord p u + t * (l1Coord p v - l1Coord p u) := by
  have h := map_add_le_add (l1Coord p) ((1 - t) • u) (t • v)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
    Real.norm_of_nonneg ht0] at h; linarith

private lemma nonneg_of_add_mul_nonneg_on_Ioc {A B t₀ : ℝ} (ht₀ : 0 < t₀) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → 0 ≤ 2 * A + t * B) : 0 ≤ A := by
  by_contra! hA; let t : ℝ := min t₀ ((-A) / (B + 1))
  have ht_pos : 0 < t := lt_min ht₀ (div_pos (neg_pos.mpr hA) (by linarith))
  have h1 : t * (B + 1) ≤ -A := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  linarith [h t ht_pos (min_le_left _ _)]

private lemma dotProduct_mulVec_eq {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (u : p → ℝ) (v : m → ℝ) : (X *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Xᵀ *ᵥ v) := by
  rw [dotProduct_comm (X *ᵥ u) v, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma card_pos_real {m : Type*} [Fintype m] [Nonempty m] :
    (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

private lemma isMinOn_advRisk_of_le_of_mulVec_eq {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {δ δbar : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ δbar) {βhat : p → ℝ} (hinterp : X *ᵥ βhat = y)
    (hmin : IsMinOn (advRisk X y δbar ν) Set.univ βhat) :
    IsMinOn (advRisk X y δ ν) Set.univ βhat := by
  rw [isMinOn_univ_iff] at hmin ⊢; intro β
  have hres0 (i : m) : y i - X i ⬝ᵥ βhat = 0 := sub_eq_zero.mpr (congrFun hinterp i).symm
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [advtraining_closeform X y le_rfl ν hν βhat]
    simpa [hres0] using advRisk_nonneg X y le_rfl ν hν β
  · have hδbar_pos : 0 < δbar := hδ_pos.trans_le hδ; have hn_pos := card_pos_real (m := m)
    have hhat_eq : ∀ d : ℝ, 0 ≤ d → advRisk X y d ν βhat = d ^ 2 * ν.coordDual hν βhat ^ 2 := by
      intro d hd; rw [advtraining_closeform X y hd ν hν βhat]
      simp [hres0, Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    have hmin_β := hmin β
    rw [hhat_eq δbar hδbar_pos.le, advtraining_closeform X y hδbar_pos.le ν hν β] at hmin_β
    rw [hhat_eq δ hδ_pos.le, advtraining_closeform X y hδ_pos.le ν hν β]
    have hdiv : ν.coordDual hν βhat ^ 2 ≤ (Fintype.card m : ℝ)⁻¹ *
        ∑ i : m, (|y i - X i ⬝ᵥ β| / δbar + ν.coordDual hν β) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hmin_β (sq_nonneg δbar)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hδbar_pos.ne'), div_eq_inv_mul,
        mul_left_comm, Finset.mul_sum] at h1
      exact h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by field_simp [hδbar_pos.ne']))
    have hterm_le : ∑ i : m, (|y i - X i ⬝ᵥ β| / δbar + ν.coordDual hν β) ^ 2 ≤
        ∑ i : m, (|y i - X i ⬝ᵥ β| / δ + ν.coordDual hν β) ^ 2 := Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (add_nonneg (div_nonneg (abs_nonneg _) hδbar_pos.le) (apply_nonneg _ _))
        (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hδ_pos hδ) le_rfl) 2
    refine (mul_le_mul_of_nonneg_left (hdiv.trans (mul_le_mul_of_nonneg_left hterm_le
      (inv_nonneg.mpr hn_pos.le))) (sq_nonneg δ)).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by field_simp [hδ_pos.ne'])

/-! ### Section 1: Robust Regression Equivalences -/

section RobustRegression

/-- **Robust regression equivalence for row-bounded disturbances (`thm:robust_training_advtrain`)**:
`robustRisk X y (rowDisturbanceSet m ν δ) β = √(n * advRisk X y δ ν β)`. -/
theorem robustRisk_rowDisturbanceSet_eq {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    robustRisk X y (rowDisturbanceSet m ν δ) β =
      Real.sqrt ((Fintype.card m : ℝ) * advRisk X y δ ν β) := by
  have hn_pos := card_pos_real (m := m); have hclose : (Fintype.card m : ℝ) * advRisk X y δ ν β =
      ∑ i : m, (|y i - X i ⬝ᵥ β| + δ * ν.coordDual hν β) ^ 2 := by
    rw [advtraining_closeform X y hδ ν hν β, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hrow : ∀ (Δ : Matrix m p ℝ) (i : m), (y - (X + Δ) *ᵥ β) i = y i - X i ⬝ᵥ β - Δ i ⬝ᵥ β :=
    fun Δ i ↦ by rw [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply]; simp [Matrix.mulVec]; ring
  rw [robustRisk_apply, hclose]; refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_dotProduct_eq_coordDual hν β
    let Δ : Matrix m p ℝ := fun i ↦ if 0 ≤ y i - X i ⬝ᵥ β then -(δ • u) else δ • u
    refine ⟨Δ, (mem_rowDisturbanceSet_iff).mpr fun i ↦ by dsimp only [Δ]; split_ifs <;>
      simp [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg hδ,
        mul_le_of_le_one_right hδ hu_norm], ?_⟩
    dsimp only; rw [l2Coord_apply]; refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hrow Δ i]; dsimp only [Δ]; split_ifs with hi
    · rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm u β, hu_eq,
        sub_neg_eq_add, abs_of_nonneg hi]
    · rw [smul_dotProduct, smul_eq_mul, dotProduct_comm u β, hu_eq,
        abs_of_neg (lt_of_not_ge hi)]; ring
  · rintro _ ⟨Δ, hΔ, rfl⟩; rw [mem_rowDisturbanceSet_iff] at hΔ; dsimp only; rw [l2Coord_apply]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sq_abs ((y - (X + Δ) *ᵥ β) i)]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hrow Δ i]; exact (abs_sub _ _).trans (add_le_add le_rfl ((abs_dotProduct_le_mul_coordDual
      ν hν (Δ i) β).trans (mul_le_mul_of_nonneg_right (hΔ i) (apply_nonneg _ _))))

/-- Minimizer equivalence between `robustRisk` on `rowDisturbanceSet m ν δ` and `advRisk`. -/
theorem isMinOn_robustRisk_rowDisturbanceSet_iff {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (βhat : p → ℝ) :
    IsMinOn (robustRisk X y (rowDisturbanceSet m ν δ)) Set.univ βhat ↔
      IsMinOn (advRisk X y δ ν) Set.univ βhat := by
  have hn_pos := card_pos_real (m := m)
  simp only [isMinOn_univ_iff, robustRisk_rowDisturbanceSet_eq X y hδ ν hν]
  exact ⟨fun h β ↦ (mul_le_mul_iff_right₀ hn_pos).mp ((Real.sqrt_le_sqrt_iff
      (mul_nonneg hn_pos.le (advRisk_nonneg X y hδ ν hν β))).mp (h β)),
    fun h β ↦ Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h β) hn_pos.le)⟩

/-- **Robust regression equivalence for column-bounded disturbances (`thm:robust_sqrtlasso`)**:
`robustRisk X y (colDisturbanceSet m p δ) β = l2Coord m (y - X *ᵥ β) + δ * l1Coord p β`. -/
theorem robustRisk_colDisturbanceSet_eq {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : p → ℝ) :
    robustRisk X y (colDisturbanceSet m p δ) β = l2Coord m (y - X *ᵥ β) + δ * l1Coord p β := by
  classical
  rw [robustRisk_apply]; let r : m → ℝ := y - X *ᵥ β; refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · let e : m → ℝ := if r = 0 then Pi.single (Classical.arbitrary m) 1 else (l2Coord m r)⁻¹ • r
    have he : l2Coord m e = 1 := by
      dsimp only [e]; split_ifs with hr
      · rw [l2Coord_apply]; simp [Pi.single_apply]
      · have hr_pos : 0 < l2Coord m r := (isDefinite_l2Coord m).pos_of_ne_zero hr
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
    let sgn : p → ℝ := fun j ↦ if 0 ≤ β j then -1 else 1
    let Δ : Matrix m p ℝ := fun i j ↦ δ * sgn j * e i
    have hΔβ : Δ *ᵥ β = -(δ * l1Coord p β) • e := by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Δ]
      have hterm : ∀ j : p, δ * sgn j * e i * β j = (-(δ * |β j|)) * e i := fun j ↦ by
        dsimp [sgn]; split_ifs with hj <;>
          [rw [abs_of_nonneg hj]; rw [abs_of_neg (lt_of_not_ge hj)]] <;> ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← l1Coord_apply]
    refine ⟨Δ, (mem_colDisturbanceSet_iff).mpr fun j ↦ by
      have hsgn_abs : |sgn j| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [show (fun i ↦ Δ i j) = (δ * sgn j) • e from rfl, map_smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hδ, hsgn_abs, mul_one, he, mul_one], ?_⟩
    dsimp only; rw [Matrix.add_mulVec, sub_add_eq_sub_sub, show y - X *ᵥ β = r from rfl, hΔβ]
    by_cases hr : r = 0
    · rw [hr, zero_sub, map_neg_eq_map, neg_smul, map_neg_eq_map, map_smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hδ (apply_nonneg _ _)), he, mul_one, map_zero, zero_add]
    · have hr_pos : 0 < l2Coord m r := (isDefinite_l2Coord m).pos_of_ne_zero hr
      conv_lhs => rw [show r = l2Coord m r • e by
        dsimp only [e]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, smul_smul,
          mul_inv_cancel₀ hr_pos.ne', one_smul]]
      rw [neg_smul, sub_neg_eq_add, ← add_smul, map_smul_eq_mul,
        Real.norm_of_nonneg (add_nonneg hr_pos.le (mul_nonneg hδ (apply_nonneg _ _))), he, mul_one]
  · rintro _ ⟨Δ, hΔ, rfl⟩; rw [mem_colDisturbanceSet_iff] at hΔ; dsimp only
    have hcol : Δ *ᵥ β = ∑ j : p, β j • (fun i ↦ Δ i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have htri : l2Coord m (Δ *ᵥ β) ≤ δ * l1Coord p β := by
      rw [hcol]; refine (seminorm_sum_le (l2Coord m) Finset.univ _).trans ?_
      simp only [map_smul_eq_mul, Real.norm_eq_abs, l1Coord_apply, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (hΔ j) (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [Matrix.add_mulVec, sub_add_eq_sub_sub]
    exact (map_sub_le_add (l2Coord m) r _).trans (add_le_add le_rfl htri)

/-- Repaired `1 / √n`-scaled equivalence between `robustRisk` on `colDisturbanceSet m p δ` and
`sqrtLassoRisk`. -/
theorem robustRisk_colDisturbanceSet_eq_sqrtLassoRisk {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : p → ℝ) :
    robustRisk X y (colDisturbanceSet m p δ) β =
      Real.sqrt (Fintype.card m) * sqrtLassoRisk X y (δ / Real.sqrt (Fintype.card m)) β := by
  have hn_pos := card_pos_real (m := m)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card m) := Real.sqrt_pos.mpr hn_pos
  rw [robustRisk_colDisturbanceSet_eq X y hδ β, sqrtLassoRisk_apply, mul_add,
    ← Real.sqrt_mul hn_pos.le, l2Coord_apply]; congr 1
  · congr 1; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  · field_simp [hsqrt_pos.ne']

/-- Minimizer equivalence between `robustRisk` on `colDisturbanceSet m p δ` and
`sqrtLassoRisk` with `1 / √n`-rescaled penalty. -/
theorem isMinOn_robustRisk_colDisturbanceSet_iff {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (βhat : p → ℝ) :
    IsMinOn (robustRisk X y (colDisturbanceSet m p δ)) Set.univ βhat ↔
      IsMinOn (sqrtLassoRisk X y (δ / Real.sqrt (Fintype.card m))) Set.univ βhat := by
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card m) := Real.sqrt_pos.mpr card_pos_real
  simp only [isMinOn_univ_iff, robustRisk_colDisturbanceSet_eq_sqrtLassoRisk X y hδ]
  exact ⟨fun h β ↦ (mul_le_mul_iff_right₀ hsqrt_pos).mp (h β),
    fun h β ↦ mul_le_mul_of_nonneg_left (h β) hsqrt_pos.le⟩

end RobustRegression

/-! ### Section 2: Quadratic Technical Inequality (`thm:techincal-ineq`) -/

section TechnicalInequality

/-- From `y ^ 2 ≤ b * y + c`, the discriminant `b ^ 2 + 4 * c` is automatically nonnegative. -/
theorem zero_le_sq_add_four_mul {y b c : ℝ} (h : y ^ 2 ≤ b * y + c) : 0 ≤ b ^ 2 + 4 * c := by
  nlinarith [sq_nonneg (2 * y - b)]

/-- **Technical quadratic inequality (`thm:techincal-ineq`)**: for any `y b c : ℝ`,
`y ^ 2 ≤ b * y + c` implies `y ^ 2 ≤ b ^ 2 + 2 * c`. -/
theorem sq_le_sq_add_two_mul_of_sq_le_mul_add {y b c : ℝ} (h : y ^ 2 ≤ b * y + c) :
    y ^ 2 ≤ b ^ 2 + 2 * c := by
  nlinarith [sq_nonneg (b - y)]

end TechnicalInequality

/-! ### Section 3: Fixed-Design Slow-Rate Prediction Error Bounds -/

section SlowRateBounds

private lemma advRisk_firstOrder_ineq {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X (X *ᵥ βstar + ε) δ (lInfCoord p)) Set.univ βhat)
    (hcond : 3 * lInfCoord p (Xᵀ *ᵥ ε) ≤ δ * l1Coord m ε) :
    let n : ℝ := Fintype.card m; let Δ : p → ℝ := βhat - βstar
    let y_bd : ℝ := (Real.sqrt n)⁻¹ * l2Coord m (X *ᵥ Δ)
    let b_bd : ℝ := δ * (l1Coord p βstar + 3 / 2 * l1Coord p βhat)
    let c_bd : ℝ := δ / (3 * n) * l1Coord m ε *
        (l1Coord p Δ + 3 * l1Coord p βstar - 3 / 2 * l1Coord p βhat) +
      δ ^ 2 * l1Coord p βhat * (l1Coord p βstar - l1Coord p βhat)
    y_bd ^ 2 ≤ b_bd * y_bd + c_bd := by
  classical
  intro n Δ y_bd b_bd c_bd; have hn_pos : 0 < n := card_pos_real
  let y : m → ℝ := X *ᵥ βstar + ε; let z : m → ℝ := X *ᵥ Δ; let r : m → ℝ := z - ε
  let c : m → ℝ := fun i ↦ if 0 < r i then -z i else if r i < 0 then z i else |z i|
  let thr : m → ℝ := fun i ↦ if r i = 0 then 1 else |r i| / (|z i| + 1)
  have hthr_nz : ∀ i : m, r i ≠ 0 → thr i = |r i| / (|z i| + 1) := fun i h0 ↦ by
    dsimp only [thr]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
  let t₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty thr)
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ by dsimp only [thr]; split_ifs with h0; exacts [zero_lt_one, by positivity])
  let a : m → ℝ := fun i ↦ |r i| + δ * l1Coord p βhat
  let d : m → ℝ := fun i ↦ c i + δ * (l1Coord p βstar - l1Coord p βhat)
  have hquad_pos : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      0 ≤ 2 * (∑ i : m, a i * d i) + t * (∑ i : m, d i ^ 2) := by
    intro t ht_pos ht_le; let βt : p → ℝ := (1 - t) • βhat + t • βstar
    have hβt_res : ∀ i : m, |y i - X i ⬝ᵥ βt| = |r i| + t * c i := fun i ↦ by
      rw [show y i - X i ⬝ᵥ βt = -(r i - t * z i) by
        simp [y, r, z, Δ, βt, Matrix.mulVec, dotProduct_add, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]; ring, abs_neg]
      have ht_thr : t ≤ thr i :=
        ht_le.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
      dsimp only [c]; split_ifs with hgt hlt
      · have h1 : t * (|z i| + 1) ≤ r i := (le_div_iff₀ (by positivity)).mp
          (ht_thr.trans_eq (by rw [hthr_nz i hgt.ne', abs_of_pos hgt]))
        rw [abs_of_nonneg (by linarith [mul_le_mul_of_nonneg_left (le_abs_self (z i)) ht_pos.le]),
          abs_of_pos hgt]; ring
      · have h1 : t * (|z i| + 1) ≤ -r i := (le_div_iff₀ (by positivity)).mp
          (ht_thr.trans_eq (by rw [hthr_nz i hlt.ne, abs_of_neg hlt]))
        rw [abs_of_nonpos (by nlinarith [neg_le_abs (z i), ht_pos.le]), abs_of_neg hlt]; ring
      · rw [le_antisymm (not_lt.mp hgt) (not_lt.mp hlt), zero_sub, abs_neg, abs_mul,
          abs_of_pos ht_pos, abs_zero, zero_add]
    have hβt_l1 := l1Coord_convex_comb_le ht_pos.le (ht_le.trans (min_le_left _ _)) βhat βstar
    have hmin_t := isMinOn_univ_iff.mp hmin βt
    rw [advtraining_closeform X y hδ (lInfCoord p) (isDefinite_lInfCoord p) βhat,
      advtraining_closeform X y hδ (lInfCoord p) (isDefinite_lInfCoord p) βt,
      coordDual_lInfCoord] at hmin_t
    have hsum_le : ∑ i : m, a i ^ 2 ≤
        ∑ i : m, (a i ^ 2 + 2 * t * (a i * d i) + t ^ 2 * d i ^ 2) :=
      calc ∑ i : m, a i ^ 2 = ∑ i : m, (|y i - X i ⬝ᵥ βhat| + δ * l1Coord p βhat) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [show y i - X i ⬝ᵥ βhat = -r i by
              simp [y, r, z, Δ, Matrix.mulVec, dotProduct_sub]; ring, abs_neg]
        _ ≤ ∑ i : m, (|y i - X i ⬝ᵥ βt| + δ * l1Coord p βt) ^ 2 :=
            (mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)).mp hmin_t
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
            have hlin : |y i - X i ⬝ᵥ βt| + δ * l1Coord p βt ≤ a i + t * d i := by
              rw [hβt_res i]; linarith [mul_le_mul_of_nonneg_left hβt_l1 hδ]
            exact (pow_le_pow_left₀ (add_nonneg (abs_nonneg _)
              (mul_nonneg hδ (apply_nonneg (l1Coord p) βt))) hlin 2).trans_eq (by ring)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le; nlinarith [ht_pos]
  have hderiv : 0 ≤ ∑ i : m, a i * d i :=
    nonneg_of_add_mul_nonneg_on_Ioc ht₀_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hquad_pos
  have hrc_sum : ∑ i : m, |r i| * c i = -l2Coord m z ^ 2 + z ⬝ᵥ ε := by
    have hterm (i : m) : |r i| * c i = -z i ^ 2 + z i * ε i := by
      dsimp only [c]; split_ifs with hgt hlt
      · rw [abs_of_pos hgt]; change (z i - ε i) * (-z i) = _; ring
      · rw [abs_of_neg hlt]; change -(z i - ε i) * z i = _; ring
      · have heq0 : r i = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [heq0, abs_zero, zero_mul, show z i = ε i from sub_eq_zero.mp heq0]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, l2Coord_sq]; rfl
  have hc_le : ∑ i : m, c i ≤ -l1Coord m r + l1Coord m ε := by
    have hterm : ∀ i : m, c i ≤ -|r i| + |ε i| := fun i ↦ by
      have hr_eq : r i = z i - ε i := rfl; dsimp only [c]; split_ifs with hgt hlt
      · rw [abs_of_pos hgt]; linarith [neg_le_abs (ε i)]
      · rw [abs_of_neg hlt]; linarith [le_abs_self (ε i)]
      · have heq0 : r i = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [heq0, abs_zero, neg_zero, zero_add, sub_eq_zero.mp heq0]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, l1Coord_apply, l1Coord_apply])
  have hsum_ad : ∑ i : m, a i * d i = (∑ i : m, |r i| * c i) + δ * l1Coord p βhat * (∑ i : m, c i) +
      δ * (l1Coord m r + n * δ * l1Coord p βhat) * (l1Coord p βstar - l1Coord p βhat) := by
    simp only [a, d, add_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← l1Coord_apply]; ring
  have hdot_bd : z ⬝ᵥ ε ≤ δ / 3 * l1Coord m ε * l1Coord p Δ := by
    have h1 : z ⬝ᵥ ε ≤ l1Coord p Δ * lInfCoord p (Xᵀ *ᵥ ε) := by
      rw [dotProduct_mulVec_eq X Δ ε]
      exact (le_abs_self _).trans (abs_dotProduct_le_l1Coord_mul_lInfCoord Δ (Xᵀ *ᵥ ε))
    nlinarith [apply_nonneg (l1Coord p) Δ]
  have hcomb : l2Coord m z ^ 2 ≤ δ / 3 * l1Coord m ε * l1Coord p Δ +
      δ * (l1Coord m ε - 2 * l1Coord m r) * l1Coord p βhat + δ * l1Coord m r * l1Coord p βstar +
      n * δ ^ 2 * l1Coord p βhat * (l1Coord p βstar - l1Coord p βhat) := by
    have h2 := mul_le_mul_of_nonneg_left hc_le (mul_nonneg hδ (apply_nonneg (l1Coord p) βhat))
    rw [hsum_ad, hrc_sum] at hderiv; linarith
  have h1 : δ * l1Coord p βhat * (l1Coord m ε - 2 * l1Coord m r) ≤
      δ * l1Coord p βhat * (3 / 2 * l1Coord m z - 1 / 2 * l1Coord m ε) :=
    mul_le_mul_of_nonneg_left (by
      have hε_le : l1Coord m ε ≤ l1Coord m z + l1Coord m r := by
        rw [show ε = z - r by ext i; simp [r]]; exact map_sub_le_add (l1Coord m) z r
      linarith [apply_nonneg (l1Coord m) r]) (mul_nonneg hδ (apply_nonneg (l1Coord p) βhat))
  have h2 : δ * l1Coord p βstar * l1Coord m r ≤ δ * l1Coord p βstar * (l1Coord m z + l1Coord m ε) :=
    mul_le_mul_of_nonneg_left (map_sub_le_add (l1Coord m) z ε)
      (mul_nonneg hδ (apply_nonneg (l1Coord p) βstar))
  have hdiv : n⁻¹ * l2Coord m z ^ 2 ≤ c_bd + n⁻¹ * l1Coord m z * b_bd :=
    (mul_le_mul_of_nonneg_left (by dsimp only [b_bd, c_bd]; field_simp [hn_pos.ne']; linarith :
      l2Coord m z ^ 2 ≤ n * c_bd + l1Coord m z * b_bd) (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hz_le_y : n⁻¹ * l1Coord m z ≤ y_bd := by
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    refine (mul_le_mul_of_nonneg_left (l1Coord_le_sqrt_card_mul_l2Coord z)
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    change n⁻¹ * (Real.sqrt n * l2Coord m z) = (Real.sqrt n)⁻¹ * l2Coord m z
    rw [show n⁻¹ * (Real.sqrt n * l2Coord m z) = (Real.sqrt n ^ 2)⁻¹ * (Real.sqrt n * l2Coord m z)
      from by rw [Real.sq_sqrt hn_pos.le]]
    field_simp [hsqrt_pos.ne']
  have hb_nn : 0 ≤ b_bd := mul_nonneg hδ (add_nonneg (apply_nonneg (l1Coord p) βstar)
    (mul_nonneg (by norm_num) (apply_nonneg (l1Coord p) βhat)))
  rw [show y_bd ^ 2 = n⁻¹ * l2Coord m z ^ 2 by
    dsimp only [y_bd]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]]
  linarith [mul_le_mul_of_nonneg_right hz_le_y hb_nn]

/-- **Cone / parameter-norm bound in `thm:pred-error-slowrate`**: for `0 < δ`, any minimizer
`βhat` of `advRisk X (X *ᵥ βstar + ε) δ lInfCoord` satisfying `3 * ‖Xᵀ ε‖_∞ ≤ δ * ‖ε‖₁`
obeys `‖βhat‖₁ ≤ 8 * ‖βstar‖₁`. -/
theorem l1Coord_le_eight_mul_of_isMinOn_advRisk {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X (X *ᵥ βstar + ε) δ (lInfCoord p)) Set.univ βhat)
    (hcond : 3 * lInfCoord p (Xᵀ *ᵥ ε) ≤ δ * l1Coord m ε) :
    l1Coord p βhat ≤ 8 * l1Coord p βstar := by
  by_contra! hgt
  have hdisc := zero_le_sq_add_four_mul (advRisk_firstOrder_ineq X βstar ε hδ.le hmin hcond)
  let n : ℝ := Fintype.card m; let s := l1Coord p βstar; let h := l1Coord p βhat
  let d := l1Coord p (βhat - βstar); let e := l1Coord m ε; change 8 * s < h at hgt
  have hn_pos : 0 < n := card_pos_real; have htri : d ≤ h + s := map_sub_le_add _ _ _
  have hs_nn : 0 ≤ s := apply_nonneg _ _
  have hh_pos : 0 < h := lt_of_le_of_lt (mul_nonneg (by norm_num) hs_nn) hgt
  have hterm1 : 4 * δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hterm2 : δ ^ 2 * (s ^ 2 + 7 * h * s - 7 / 4 * h ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hδ) (by nlinarith [sq_pos_of_pos hh_pos])
  change 0 ≤ (δ * (s + 3 / 2 * h)) ^ 2 +
      4 * (δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) + δ ^ 2 * h * (s - h)) at hdisc
  linarith [show (δ * (s + 3 / 2 * h)) ^ 2 +
      4 * (δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) + δ ^ 2 * h * (s - h)) =
      4 * δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) +
        δ ^ 2 * (s ^ 2 + 7 * h * s - 7 / 4 * h ^ 2) by ring]

/-- **Fixed-design slow-rate prediction error bound for `ℓ^∞`-adversarial training
(`thm:pred-error-slowrate`)**: assuming `0 ≤ δ` and `3 * ‖Xᵀ ε‖_∞ ≤ δ * ‖ε‖₁`,
`(1/n) ‖X (βhat - βstar)‖₂² ≤ 8 δ ‖βstar‖₁ ((1/n) ‖ε‖₁ + 10 δ ‖βstar‖₁)`. -/
theorem pred_error_slowrate_adv {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X (X *ᵥ βstar + ε) δ (lInfCoord p)) Set.univ βhat)
    (hcond : 3 * lInfCoord p (Xᵀ *ᵥ ε) ≤ δ * l1Coord m ε) :
    (Fintype.card m : ℝ)⁻¹ * l2Coord m (X *ᵥ (βhat - βstar)) ^ 2 ≤
      8 * δ * l1Coord p βstar *
        ((Fintype.card m : ℝ)⁻¹ * l1Coord m ε + 10 * δ * l1Coord p βstar) := by
  have hn_pos := card_pos_real (m := m)
  have hquad := advRisk_firstOrder_ineq X βstar ε hδ hmin hcond
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simpa [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] using hquad
  · have h8 := l1Coord_le_eight_mul_of_isMinOn_advRisk X βstar ε hδ_pos hmin hcond
    have hsq := sq_le_sq_add_two_mul_of_sq_le_mul_add hquad
    rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] at hsq
    let n : ℝ := Fintype.card m; let s := l1Coord p βstar; let h := l1Coord p βhat
    let d := l1Coord p (βhat - βstar); let e := l1Coord m ε
    have htri : d ≤ h + s := map_sub_le_add (l1Coord p) βhat βstar
    have hs_nn : 0 ≤ s := apply_nonneg _ _; have hh_nn : 0 ≤ h := apply_nonneg _ _
    have hterm1 : 2 * δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) ≤ 8 * δ * s * (n⁻¹ * e) := by
      have hle : d + 3 * s - 3 / 2 * h ≤ 4 * s := by linarith
      have hle2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * δ / (3 * n) * e by positivity)
      linarith [(by ring : 2 * δ / (3 * n) * e * (4 * s) = 8 / 3 * (δ * s * (n⁻¹ * e))),
        show 0 ≤ δ * s * (n⁻¹ * e) by positivity]
    have hterm2 : δ ^ 2 * (s ^ 2 + 5 * h * s + 1 / 4 * h ^ 2) ≤ 8 * δ * s * (10 * δ * s) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : s ^ 2 + 5 * h * s + 1 / 4 * h ^ 2 ≤ 80 * s ^ 2)
        (sq_nonneg δ)).trans_eq (by ring)
    change n⁻¹ * l2Coord m (X *ᵥ (βhat - βstar)) ^ 2 ≤ _ at hsq
    rw [show (δ * (s + 3 / 2 * h)) ^ 2 +
        2 * (δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) + δ ^ 2 * h * (s - h)) =
        2 * δ / (3 * n) * e * (d + 3 * s - 3 / 2 * h) +
          δ ^ 2 * (s ^ 2 + 5 * h * s + 1 / 4 * h ^ 2) by ring] at hsq
    exact hsq.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Strict-inequality form of `thm:pred-error-slowrate` (`main.tex:430`). -/
theorem pred_error_slowrate_adv_strict {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) (hε : 0 < l1Coord m ε)
    {δ : ℝ} {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X (X *ᵥ βstar + ε) δ (lInfCoord p)) Set.univ βhat)
    (hcond : 3 * lInfCoord p (Xᵀ *ᵥ ε) / l1Coord m ε < δ) :
    (Fintype.card m : ℝ)⁻¹ * l2Coord m (X *ᵥ (βhat - βstar)) ^ 2 ≤
      8 * δ * l1Coord p βstar *
        ((Fintype.card m : ℝ)⁻¹ * l1Coord m ε + 10 * δ * l1Coord p βstar) :=
  pred_error_slowrate_adv X βstar ε
    ((div_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) hε.le).trans hcond.le)
    hmin ((div_lt_iff₀ hε).mp hcond).le

/-- **Fixed-design slow-rate prediction error bound for Lasso (`thm:pred-error-slowrate-lasso`)**:
if `3 * ‖n⁻¹ • (Xᵀ *ᵥ ε)‖_∞ ≤ lam`, then `(1/n) ‖X (βhat - βstar)‖₂² ≤ 8 * lam * ‖βstar‖₁`. -/
theorem pred_error_slowrate_lasso {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {lam : ℝ} {βhat : p → ℝ}
    (hmin : IsMinOn (lassoRisk X (X *ᵥ βstar + ε) lam) Set.univ βhat)
    (hlam : 3 * lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ ε)) ≤ lam) :
    (Fintype.card m : ℝ)⁻¹ * l2Coord m (X *ᵥ (βhat - βstar)) ^ 2 ≤ 8 * lam * l1Coord p βstar := by
  have hn_pos : (0 : ℝ) < Fintype.card m := card_pos_real
  have hlam_nn : 0 ≤ lam := (mul_nonneg (by norm_num) (apply_nonneg _ _)).trans hlam
  let y : m → ℝ := X *ᵥ βstar + ε; let Δ : p → ℝ := βhat - βstar; let z : m → ℝ := X *ᵥ Δ
  let A : ℝ := (Fintype.card m : ℝ)⁻¹ * (z ⬝ᵥ ε - l2Coord m z ^ 2) +
    lam / 2 * (l1Coord p βstar - l1Coord p βhat)
  let B : ℝ := (Fintype.card m : ℝ)⁻¹ * l2Coord m z ^ 2; have hA_nn : 0 ≤ A := by
    refine nonneg_of_add_mul_nonneg_on_Ioc (A := A) (B := B) zero_lt_one
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)) fun t ht0 ht1 ↦ ?_
    let βt : p → ℝ := (1 - t) • βhat + t • βstar
    have hmin_t := isMinOn_univ_iff.mp hmin βt; rw [lassoRisk_apply, lassoRisk_apply] at hmin_t
    have hpt (i : m) : |y i - X i ⬝ᵥ βt| ^ 2 =
        |y i - X i ⬝ᵥ βhat| ^ 2 + 2 * t * (z i * ε i - z i ^ 2) + t ^ 2 * z i ^ 2 := by
      simp only [sq_abs, y, z, Δ, βt, Pi.add_apply, Matrix.mulVec, dotProduct_add,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have hquad_eq : ∑ i : m, |y i - X i ⬝ᵥ βt| ^ 2 = ∑ i : m, |y i - X i ⬝ᵥ βhat| ^ 2 +
        2 * t * (z ⬝ᵥ ε - l2Coord m z ^ 2) + t ^ 2 * l2Coord m z ^ 2 := by
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        l2Coord_sq]; rfl
    have hmul_l1 := mul_le_mul_of_nonneg_left (l1Coord_convex_comb_le ht0.le ht1 βhat βstar) hlam_nn
    rw [hquad_eq] at hmin_t; exact nonneg_of_mul_nonneg_right (by dsimp only [A, B]; linarith) ht0
  have hdot_le : (Fintype.card m : ℝ)⁻¹ * (z ⬝ᵥ ε) ≤
      lam / 3 * (l1Coord p βhat + l1Coord p βstar) := by
    rw [show (Fintype.card m : ℝ)⁻¹ * (z ⬝ᵥ ε) = ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ ε)) ⬝ᵥ Δ by
      rw [dotProduct_mulVec_eq X Δ ε, dotProduct_comm Δ, smul_dotProduct, smul_eq_mul]]
    exact ((le_abs_self _).trans (abs_dotProduct_le_lInfCoord_mul_l1Coord _ Δ)).trans (mul_le_mul
      (by linarith) (map_sub_le_add _ βhat βstar) (apply_nonneg _ _) (by positivity))
  dsimp only [A] at hA_nn; linarith [mul_nonneg hlam_nn (apply_nonneg (l1Coord p) βstar),
    mul_nonneg hlam_nn (apply_nonneg (l1Coord p) βhat)]

/-- Strict-inequality form of `thm:pred-error-slowrate-lasso` (`main.tex:441`). -/
theorem pred_error_slowrate_lasso_strict {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {lam : ℝ} {βhat : p → ℝ}
    (hmin : IsMinOn (lassoRisk X (X *ᵥ βstar + ε) lam) Set.univ βhat)
    (hlam : 3 * lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ ε)) < lam) :
    (Fintype.card m : ℝ)⁻¹ * l2Coord m (X *ᵥ (βhat - βstar)) ^ 2 ≤ 8 * lam * l1Coord p βstar :=
  pred_error_slowrate_lasso X βstar ε hmin hlam.le

/-- **Threshold separation under large noise (Remark `On the relation between δ̄ and δ*`,
`main.tex:459-461`)**: if an `ℓ¹`-minimum-norm interpolator `βhat` minimizes `advRisk` at radius
`δbar`, and the slow-rate bound evaluated at `δstar = 3 ‖Xᵀ ε‖_∞ / ‖ε‖₁` is strictly less
than `n⁻¹ ‖ε‖₂²`, then `δbar < δstar`. -/
theorem deltaBar_lt_deltaStar_of_large_noise {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (βstar : p → ℝ) (ε : m → ℝ) {δbar : ℝ} {βhat : p → ℝ}
    (hinterp : IsMinNormInterpolator X (X *ᵥ βstar + ε)
      (lInfCoord p) (isDefinite_lInfCoord p) βhat)
    (hmin : IsMinOn (advRisk X (X *ᵥ βstar + ε) δbar (lInfCoord p)) Set.univ βhat)
    (hε : 0 < l1Coord m ε)
    (hlarge : let δstar := 3 * lInfCoord p (Xᵀ *ᵥ ε) / l1Coord m ε
      8 * δstar * l1Coord p βstar * ((Fintype.card m : ℝ)⁻¹ * l1Coord m ε +
        10 * δstar * l1Coord p βstar) < (Fintype.card m : ℝ)⁻¹ * l2Coord m ε ^ 2) :
    δbar < 3 * lInfCoord p (Xᵀ *ᵥ ε) / l1Coord m ε := by
  by_contra! hle; let δstar : ℝ := 3 * lInfCoord p (Xᵀ *ᵥ ε) / l1Coord m ε
  have hδstar_nn : 0 ≤ δstar := div_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) hε.le
  have hinterp_eq : X *ᵥ βhat = X *ᵥ βstar + ε := (isMinNormInterpolator_iff.mp hinterp).1
  have hbound := pred_error_slowrate_adv X βstar ε hδstar_nn
    (isMinOn_advRisk_of_le_of_mulVec_eq X (X *ᵥ βstar + ε) (lInfCoord p)
      (isDefinite_lInfCoord p) hδstar_nn hle hinterp_eq hmin)
    (by dsimp only [δstar]; rw [div_mul_cancel₀ _ hε.ne'])
  rw [show X *ᵥ (βhat - βstar) = ε by rw [mulVec_sub, hinterp_eq]; ext i; simp] at hbound
  exact (not_lt_of_ge hbound) hlarge

/-- Existence of a global minimizer of `ℓ^∞`-adversarial risk for every `δ > 0`. -/
theorem exists_isMinOn_advRisk_lInf {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ βhat : p → ℝ, IsMinOn (advRisk X y δ (lInfCoord p)) Set.univ βhat := by
  let f := advRisk X y δ (lInfCoord p); let R : ℝ := Real.sqrt (f 0) / δ
  let K : Set (p → ℝ) := {β : p → ℝ | l1Coord p β ≤ R}
  have hf0 : 0 ≤ f 0 := advRisk_nonneg X y hδ.le (lInfCoord p) (isDefinite_lInfCoord p) 0
  have h0_mem : (0 : p → ℝ) ∈ K := by simpa [K] using div_nonneg (Real.sqrt_nonneg (f 0)) hδ.le
  have hf_cont : Continuous f := continuousOn_univ.mp ((convexOn_advRisk X y hδ.le
    (lInfCoord p) (isDefinite_lInfCoord p)).continuousOn isOpen_univ)
  obtain ⟨βhat, _, hβhat_min⟩ := (isCompact_closedBall_of_isDefinite (isDefinite_l1Coord p)
    R).exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  refine ⟨βhat, isMinOn_univ_iff.mpr fun β ↦ ?_⟩; by_cases hβ : β ∈ K
  · exact hβhat_min hβ
  · have hn_pos : (0 : ℝ) < Fintype.card m := card_pos_real
    have hsq : f 0 < (δ * l1Coord p β) ^ 2 := by
      simpa [Real.sq_sqrt hf0] using pow_lt_pow_left₀
        ((div_lt_iff₀' hδ).mp (lt_of_not_ge hβ)) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    have hlower : (δ * l1Coord p β) ^ 2 ≤ f β := by
      dsimp only [f]; rw [advtraining_closeform X y hδ.le (lInfCoord p) (isDefinite_lInfCoord p) β,
        coordDual_lInfCoord]
      calc (δ * l1Coord p β) ^ 2 = (Fintype.card m : ℝ)⁻¹ * ∑ _i : m, (δ * l1Coord p β) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
            (mul_nonneg hδ.le (apply_nonneg _ _)) (le_add_of_nonneg_left (abs_nonneg _)) 2)
            (inv_nonneg.mpr hn_pos.le)
    exact (hβhat_min h0_mem).trans (hsq.trans_le hlower).le

end SlowRateBounds

/-! ### Section 4: High-Dimensional Pivotal Concentration Analysis -/

section HighDimensionalAnalysis

private lemma aemeasurable_linearForm {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] {ε : m → Ω → ℝ} (hε : ∀ i, AEMeasurable (ε i) μ) (w : m → ℝ) :
    AEMeasurable (fun ω ↦ ∑ i : m, w i * ε i ω) μ :=
  Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ aemeasurable_const.mul (hε i)

/-- **High-dimensional gradient-noise bound (`eq:upper_bound_Xtee`, `main.tex:1054`)**:
for i.i.d. `N(0, v)` noise `ε` and fixed design `X` with `|X i j| ≤ M`,
`‖n⁻¹ (Xᵀ *ᵥ ε)‖_∞ ≤ M √v √(2 log (p / γ) / n)` with probability at least `1 - 2 γ`. -/
theorem highDim_lInf_X_transpose_noise_probReal
    {Ω m p : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {ε : m → Ω → ℝ} (hindep : iIndepFun ε μ) {v : ℝ≥0} (hv : 0 < v)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 v) μ)
    (X : Matrix m p ℝ) {M : ℝ} (hM : 0 ≤ M) (hX : ∀ i j, |X i j| ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 - 2 * γ ≤
      μ.real {ω | lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω)) ≤
        M * Real.sqrt v * Real.sqrt (2 * Real.log (Fintype.card p / γ) / Fintype.card m)} := by
  have hn_pos := card_pos_real (m := m); have hp_pos := card_pos_real (m := p)
  have hlog_nn : 0 ≤ Real.log (Fintype.card p / γ) := Real.log_nonneg
    ((one_le_div hγ0).mpr (hγ1.trans (by exact_mod_cast Fintype.card_pos (α := p))))
  let τ : ℝ := M * Real.sqrt v * Real.sqrt (2 * Real.log (Fintype.card p / γ) / Fintype.card m)
  have hτ_nn : 0 ≤ τ := by positivity
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hX0 : ∀ i j, X i j = 0 := fun i j ↦ abs_nonpos_iff.mp (hX i j)
    rw [show {ω | lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω)) ≤ τ} = Set.univ by
      ext ω; simp [show (Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω) = 0 by
        ext j; simp [Matrix.mulVec, dotProduct, hX0], hτ_nn], probReal_univ]; linarith
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
    let V : ℝ := M ^ 2 * (v : ℝ) / Fintype.card m; have hV_pos : 0 < V := by positivity
    let Z : p → Ω → ℝ := fun j ω ↦ ∑ i : m, ((Fintype.card m : ℝ)⁻¹ * X i j) * ε i ω
    have hZ_eq : ∀ j ω, ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω)) j = Z j ω :=
      fun j ω ↦ by simp [Z, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hnull : NullMeasurableSet (⋃ j : p, {ω | τ < |Z j ω|}) μ :=
      NullMeasurableSet.iUnion fun j ↦ (continuous_abs.measurable.comp_aemeasurable
        (aemeasurable_linearForm (fun i ↦ (hε i).aemeasurable) _)).nullMeasurable measurableSet_Ioi
    rw [show {ω | lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω)) ≤ τ} =
        (⋃ j : p, {ω | τ < |Z j ω|})ᶜ by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_lt,
        Set.mem_ofPred_eq, lInfCoord_le_iff hτ_nn, hZ_eq], probReal_compl_eq_one_sub₀ hnull]
    have hcol_tail : ∀ j : p, μ.real {ω | τ < |Z j ω|} ≤ 2 * γ / Fintype.card p := fun j ↦ by
      have hvar_le : ∑ i : m, ((Fintype.card m : ℝ)⁻¹ * X i j) ^ 2 * (v : ℝ) ≤ V := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card m : ℝ)⁻¹ ^ 2 * M ^ 2 * (v : ℝ))
          fun i _ ↦ ?_).trans_eq
          (by simp [V, Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne'])
        rw [mul_pow, ← sq_abs (X i j)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hX i j) 2) (sq_nonneg _)) hv_pos.le
      have hsub : {ω | τ < |Z j ω|} ⊆ {ω | τ ≤ |Z j ω|} := fun _ (hω : _ < _) ↦ hω.le
      have hmono := (measureReal_mono hsub (measure_ne_top μ _)).trans
        (measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal hindep hε
          (fun i ↦ (Fintype.card m : ℝ)⁻¹ * X i j) Finset.univ hτ_nn hV_pos hvar_le)
      have harg : -τ ^ 2 / (2 * V) = Real.log (γ / Fintype.card p) := by
        dsimp only [τ, V]; rw [mul_pow, mul_pow, Real.sq_sqrt hv_pos.le,
          Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) hn_pos.le),
          ← inv_div (Fintype.card p : ℝ) γ, Real.log_inv]
        field_simp [hn_pos.ne', hM_pos.ne', hv_pos.ne']
      exact hmono.trans_eq (by rw [harg, Real.exp_log (div_pos hγ0 hp_pos)]; ring)
    linarith [(measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦
      hcol_tail j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hp_pos.ne']))]

/-- **High-dimensional empirical `ℓ¹`-noise lower bound (`main.tex:1062`)**:
for i.i.d. `N(0, v)` noise `ε`, `n⁻¹ ‖ε‖₁ ≥ (√(2/π) - 2 √(log(1/γ) / n)) √v` with probability
at least `1 - γ`. -/
theorem highDim_empirical_l1_noise_probReal
    {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Nonempty m]
    {ε : m → Ω → ℝ} (hindep : iIndepFun ε μ) {v : ℝ≥0} (hv : 0 < v)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 v) μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 - γ ≤
      μ.real {ω |
        (Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m)) *
          Real.sqrt v ≤ (Fintype.card m : ℝ)⁻¹ * l1Coord m (fun i ↦ ε i ω)} := by
  have hlhs : Real.sqrt (2 * (v : ℝ) / Real.pi) -
      2 * Real.sqrt v * Real.sqrt (Real.log (1 / γ) / Fintype.card m) =
      (Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m)) *
        Real.sqrt v := by
    rw [sub_mul, ← Real.sqrt_mul (by positivity) (v : ℝ), div_mul_eq_mul_div]; ring
  simpa only [hlhs, l1Coord_apply] using
    inv_card_sum_abs_ge_sqrt_log_probReal_of_hasLaw_gaussianReal hindep hv hε hγ0 hγ1

/-- **Variance-free pivotal condition (`main.tex:1064-1066`)**: setting
`δ ≥ 3 M √(2 log(p/γ) / n) / c_low` (independent of noise variance `v`) satisfies
`3 ‖Xᵀ ε‖_∞ ≤ δ ‖ε‖₁` with probability at least `1 - 3 γ`. -/
theorem highDim_pivotal_cond_probReal
    {Ω m p : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {ε : m → Ω → ℝ} (hindep : iIndepFun ε μ) {v : ℝ≥0} (hv : 0 < v)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 v) μ)
    (X : Matrix m p ℝ) {M : ℝ} (hM : 0 ≤ M) (hX : ∀ i j, |X i j| ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc : 0 < Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m))
    {δ : ℝ}
    (hδ : 3 * M * Real.sqrt (2 * Real.log (Fintype.card p / γ) / Fintype.card m) /
      (Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m)) ≤ δ) :
    1 - 3 * γ ≤
      μ.real {ω | 3 * lInfCoord p (Xᵀ *ᵥ fun i ↦ ε i ω) ≤ δ * l1Coord m (fun i ↦ ε i ω)} := by
  have hn_pos := card_pos_real (m := m)
  let c_low : ℝ := Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m)
  let τ : ℝ := M * Real.sqrt v * Real.sqrt (2 * Real.log (Fintype.card p / γ) / Fintype.card m)
  let E₁ : Set Ω := {ω | lInfCoord p ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ fun i ↦ ε i ω)) ≤ τ}
  let E₂ : Set Ω := {ω | c_low * Real.sqrt v ≤ (Fintype.card m : ℝ)⁻¹ * l1Coord m (fun i ↦ ε i ω)}
  have hE₁ := highDim_lInf_X_transpose_noise_probReal hindep hv hε X hM hX hγ0 hγ1
  have hE₂ := highDim_empirical_l1_noise_probReal hindep hv hε hγ0 hγ1
  have hτ_nn : 0 ≤ τ := by positivity
  have hnull₁ : NullMeasurableSet E₁ μ := by
    rw [show E₁ = ⋂ j : p, {ω | |∑ i : m, ((Fintype.card m : ℝ)⁻¹ * X i j) * ε i ω| ≤ τ} by
      ext ω; simp only [E₁, Set.mem_ofPred_eq, lInfCoord_le_iff hτ_nn, Set.mem_iInter]
      exact forall_congr' fun j ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]]
    exact NullMeasurableSet.iInter fun j ↦ (continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_linearForm (fun i ↦ (hε i).aemeasurable) _)).nullMeasurable measurableSet_Iic
  have hnull₂ : NullMeasurableSet E₂ μ := (by
    simpa only [Function.comp_def, l1Coord_apply] using
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        continuous_abs.measurable.comp_aemeasurable (hε i).aemeasurable).const_mul
        (Fintype.card m : ℝ)⁻¹ :
    AEMeasurable (fun ω ↦ (Fintype.card m : ℝ)⁻¹ * l1Coord m (fun i ↦ ε i ω))
      μ).nullMeasurable measurableSet_Ici
  have hinter_prob : 1 - 3 * γ ≤ μ.real (E₁ ∩ E₂) := by
    have h1 := probReal_compl_eq_one_sub₀ hnull₁; have h2 := probReal_compl_eq_one_sub₀ hnull₂
    have h3 := probReal_compl_eq_one_sub₀ (hnull₁.inter hnull₂)
    have hu := Set.compl_inter E₁ E₂ ▸ measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ; linarith
  refine hinter_prob.trans (measureReal_mono (fun ω ⟨hω₁, hω₂⟩ ↦ ?_) (measure_ne_top μ _))
  have h1 : (Fintype.card m : ℝ)⁻¹ * lInfCoord p (Xᵀ *ᵥ fun i ↦ ε i ω) ≤ τ := by
    simpa only [E₁, Set.mem_ofPred_eq, map_smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] using hω₁
  have h3τ : 3 * τ ≤ δ * (c_low * Real.sqrt v) := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hδ) (Real.sqrt_nonneg (v : ℝ))
    dsimp only [τ] at *; linarith
  have hscaled := (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
    (h3τ.trans (mul_le_mul_of_nonneg_left hω₂ ((div_nonneg (by positivity) hc.le).trans hδ)))
  have hmul := mul_le_mul_of_nonneg_left hscaled hn_pos.le
  field_simp [hn_pos.ne'] at hmul; exact hmul

/-- **High-probability variance-free slow-rate prediction error bound (`main.tex:1064-1066`)**:
with `δ` chosen independently of noise variance `v`, any minimizer `βhat ω` of `ℓ^∞`-adversarial
training satisfies the slow-rate prediction error bound with probability at least `1 - 3 γ`. -/
theorem highDim_pivotal_adv_slowrate_probReal
    {Ω m p : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {ε : m → Ω → ℝ} (hindep : iIndepFun ε μ) {v : ℝ≥0} (hv : 0 < v)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 v) μ)
    (X : Matrix m p ℝ) {M : ℝ} (hM : 0 ≤ M) (hX : ∀ i j, |X i j| ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc : 0 < Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m))
    {δ : ℝ}
    (hδ : 3 * M * Real.sqrt (2 * Real.log (Fintype.card p / γ) / Fintype.card m) /
      (Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / Fintype.card m)) ≤ δ)
    (βstar : p → ℝ) (βhat : Ω → p → ℝ)
    (hmin : ∀ ω, IsMinOn (advRisk X (X *ᵥ βstar + fun i ↦ ε i ω) δ (lInfCoord p))
      Set.univ (βhat ω)) :
    1 - 3 * γ ≤
      μ.real {ω | (Fintype.card m : ℝ)⁻¹ * l2Coord m (X *ᵥ (βhat ω - βstar)) ^ 2 ≤
        8 * δ * l1Coord p βstar *
          ((Fintype.card m : ℝ)⁻¹ * l1Coord m (fun i ↦ ε i ω) + 10 * δ * l1Coord p βstar)} :=
  (highDim_pivotal_cond_probReal hindep hv hε X hM hX hγ0 hγ1 hc hδ).trans
    (measureReal_mono (fun ω hω ↦ pred_error_slowrate_adv X βstar (fun i ↦ ε i ω)
      ((div_nonneg (by positivity) hc.le).trans hδ) (hmin ω) hω) (measure_ne_top μ _))

end HighDimensionalAnalysis

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-degenerate `Fin 2 × Fin 2` witness checking `thm:robust_training_advtrain`,
`thm:robust_sqrtlasso` (repaired `1/√n` scaling), `thm:pred-error-slowrate`, and
`thm:pred-error-slowrate-lasso`. -/
theorem sparseRecovery_finTwo_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 4, 1]
    let βstar : Fin 2 → ℝ := ![5 / 2, 1]; let ε : Fin 2 → ℝ := ![1, -1]
    let y : Fin 2 → ℝ := X *ᵥ βstar + ε; let ν := lInfCoord (Fin 2)
    let βhat_adv : Fin 2 → ℝ := ![5 / 2, 0]; let βhat_lasso : Fin 2 → ℝ := ![41 / 16, 0]
    (IsMinOn (advRisk X y 2 ν) Set.univ βhat_adv ∧
      IsMinOn (robustRisk X y (rowDisturbanceSet (Fin 2) ν 2)) Set.univ βhat_adv ∧
      robustRisk X y (rowDisturbanceSet (Fin 2) ν 2) βhat_adv = Real.sqrt 61 ∧
      l1Coord (Fin 2) βhat_adv ≤ 8 * l1Coord (Fin 2) βstar ∧
      (2 : ℝ)⁻¹ * l2Coord (Fin 2) (X *ᵥ (βhat_adv - βstar)) ^ 2 ≤
        8 * 2 * l1Coord (Fin 2) βstar *
          ((2 : ℝ)⁻¹ * l1Coord (Fin 2) ε + 10 * 2 * l1Coord (Fin 2) βstar)) ∧
    (IsMinOn (lassoRisk X y 2) Set.univ βhat_lasso ∧
      (2 : ℝ)⁻¹ * l2Coord (Fin 2) (X *ᵥ (βhat_lasso - βstar)) ^ 2 ≤
        8 * 2 * l1Coord (Fin 2) βstar) ∧
    (robustRisk X y (colDisturbanceSet (Fin 2) (Fin 2) 2) βhat_adv = 6 ∧
      Real.sqrt 2 * sqrtLassoRisk X y (2 / Real.sqrt 2) βhat_adv = 6 ∧
      IsMinOn (robustRisk X y (colDisturbanceSet (Fin 2) (Fin 2) 6)) Set.univ ![0, 0] ∧
      IsMinOn (sqrtLassoRisk X y (6 / Real.sqrt 2)) Set.univ ![0, 0]) := by
  intro X βstar ε y ν βhat_adv βhat_lasso
  have hdot0 : ∀ w : Fin 2 → ℝ, X 0 ⬝ᵥ w = 4 * w 0 :=
    fun w ↦ by simp [X, dotProduct, Fin.sum_univ_two]
  have hdot1 : ∀ w : Fin 2 → ℝ, X 1 ⬝ᵥ w = 4 * w 0 + w 1 :=
    fun w ↦ by simp [X, dotProduct, Fin.sum_univ_two]
  have hy_eq : y = ![11, 10] := by
    ext i; fin_cases i
    · change X 0 ⬝ᵥ βstar + ε 0 = 11; rw [hdot0]; simp [βstar, ε]; norm_num
    · change X 1 ⬝ᵥ βstar + ε 1 = 10; rw [hdot1]; simp [βstar, ε]; norm_num
  have hν : ν.IsDefinite := isDefinite_lInfCoord (Fin 2)
  have hadv_val : advRisk X y 2 ν βhat_adv = (2 : ℝ)⁻¹ * 61 := by
    rw [advtraining_closeform X y (by norm_num) ν hν βhat_adv, coordDual_lInfCoord, hy_eq]
    simp only [Fintype.card_fin, l1Coord_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hdot0, hdot1]; norm_num [βhat_adv]
  have hmin_adv : IsMinOn (advRisk X y 2 ν) Set.univ βhat_adv := by
    rw [isMinOn_univ_iff]; intro β
    rw [hadv_val, advtraining_closeform X y (by norm_num) ν hν β, coordDual_lInfCoord, hy_eq]
    simp only [Fintype.card_fin, l1Coord_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hdot0, hdot1]
    let b₀ : ℝ := β 0; let b₁ : ℝ := β 1
    have hsq1 := pow_le_pow_left₀ (by positivity)
      (by linarith [abs_nonneg b₁] : |11 - 4 * b₀| + 2 * |b₀| ≤ |11 - 4 * b₀| + 2 * (|b₀| + |b₁|)) 2
    have hsq2 := pow_le_pow_left₀ (by positivity) (by
      have := abs_add_le (10 - (4 * b₀ + b₁)) b₁
      rw [show 10 - (4 * b₀ + b₁) + b₁ = 10 - 4 * b₀ by ring] at this; linarith [abs_nonneg b₁] :
      |10 - 4 * b₀| + 2 * |b₀| ≤ |10 - (4 * b₀ + b₁)| + 2 * (|b₀| + |b₁|)) 2
    suffices h1d : (61 : ℝ) ≤ (|11 - 4 * b₀| + 2 * |b₀|) ^ 2 + (|10 - 4 * b₀| + 2 * |b₀|) ^ 2 by
      dsimp only [b₀, b₁] at hsq1 hsq2 h1d; linarith
    rcases le_total b₀ 0 with hb0 | hb0
    · rw [abs_of_nonpos hb0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg hb0]; rcases le_total (4 * b₀) 10 with h10 | h10
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
      · rcases le_total (4 * b₀) 11 with h11 | h11
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          nlinarith [mul_nonneg (show 0 ≤ 2 * b₀ - 5 by linarith) (show 0 ≤ 5 * b₀ - 8 by linarith)]
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; nlinarith
  have hrob_row_val : robustRisk X y (rowDisturbanceSet (Fin 2) ν 2) βhat_adv = Real.sqrt 61 := by
    rw [robustRisk_rowDisturbanceSet_eq X y (by norm_num) ν hν βhat_adv, hadv_val]; norm_num
  have hinf_ε : lInfCoord (Fin 2) (Xᵀ *ᵥ ε) = 1 := by
    rw [lInfCoord_eq_sup']; simp [X, ε, Matrix.mulVec, dotProduct, Fin.univ_succ]
  have hcond_adv : 3 * lInfCoord (Fin 2) (Xᵀ *ᵥ ε) ≤ 2 * l1Coord (Fin 2) ε := by
    rw [hinf_ε, l1Coord_apply, Fin.sum_univ_two]; norm_num [ε]
  have hmin_lasso : IsMinOn (lassoRisk X y 2) Set.univ βhat_lasso := by
    rw [isMinOn_univ_iff]; intro β; rw [lassoRisk_apply, lassoRisk_apply, hy_eq]
    simp only [Fintype.card_fin, l1Coord_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hdot0, hdot1, sq_abs, show βhat_lasso 0 = 41 / 16 from rfl,
      show βhat_lasso 1 = 0 from rfl]; norm_num
    nlinarith [sq_nonneg (4 * (β 0 - 41 / 16) + β 1 / 2), le_abs_self (β 0),
      le_abs_self (β 1), neg_le_abs (β 1)]
  have hcond_lasso : 3 * lInfCoord (Fin 2) ((Fintype.card (Fin 2) : ℝ)⁻¹ • (Xᵀ *ᵥ ε)) ≤ 2 := by
    rw [Fintype.card_fin, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num), hinf_ε]; norm_num
  have hcol_val : robustRisk X y (colDisturbanceSet (Fin 2) (Fin 2) 2) βhat_adv = 6 := by
    rw [robustRisk_colDisturbanceSet_eq X y (by norm_num) βhat_adv, hy_eq, l2Coord_apply,
      l1Coord_apply, Fin.sum_univ_two, Fin.sum_univ_two, show X *ᵥ βhat_adv = ![10, 10] by
        ext i; fin_cases i <;> simp [X, βhat_adv, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> norm_num]
    norm_num [βhat_adv]
  have hsqrt_val : Real.sqrt 2 * sqrtLassoRisk X y (2 / Real.sqrt 2) βhat_adv = 6 := by
    simpa [hcol_val] using
      (robustRisk_colDisturbanceSet_eq_sqrtLassoRisk X y (δ := 2) (by norm_num) βhat_adv).symm
  have hmin_col6 : IsMinOn (robustRisk X y (colDisturbanceSet (Fin 2) (Fin 2) 6)) Set.univ
      (![0, 0] : Fin 2 → ℝ) := by
    rw [isMinOn_univ_iff]; intro β
    rw [robustRisk_colDisturbanceSet_eq X y (by norm_num),
      robustRisk_colDisturbanceSet_eq X y (by norm_num),
      show l1Coord (Fin 2) ![0, 0] = 0 by rw [l1Coord_apply, Fin.sum_univ_two]; norm_num,
      show X *ᵥ (![0, 0] : Fin 2 → ℝ) = 0 by
        ext i; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      sub_zero, mul_zero, add_zero]
    have hXβ : l2Coord (Fin 2) (X *ᵥ β) ≤ 6 * l1Coord (Fin 2) β := by
      rw [l2Coord_apply, l1Coord_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      change (X 0 ⬝ᵥ β) ^ 2 + (X 1 ⬝ᵥ β) ^ 2 ≤ _; rw [hdot0, hdot1]
      nlinarith [sq_abs (β 0), sq_abs (β 1), abs_nonneg (β 0), abs_nonneg (β 1),
        abs_mul (β 0) (β 1), le_abs_self (β 0 * β 1)]
    linarith [show l2Coord (Fin 2) y ≤ l2Coord (Fin 2) (y - X *ᵥ β) + l2Coord (Fin 2) (X *ᵥ β) by
      simpa [sub_add_cancel] using map_add_le_add (l2Coord (Fin 2)) (y - X *ᵥ β) (X *ᵥ β)]
  refine ⟨⟨hmin_adv, (isMinOn_robustRisk_rowDisturbanceSet_iff X y (by norm_num) ν hν βhat_adv).mpr
      hmin_adv, hrob_row_val,
    by simpa using l1Coord_le_eight_mul_of_isMinOn_advRisk X βstar ε (by norm_num) hmin_adv
        hcond_adv,
    by simpa using pred_error_slowrate_adv X βstar ε (by norm_num) hmin_adv hcond_adv⟩,
    ⟨hmin_lasso, by simpa using pred_error_slowrate_lasso X βstar ε hmin_lasso hcond_lasso⟩,
    ⟨hcol_val, hsqrt_val, hmin_col6,
      (isMinOn_robustRisk_colDisturbanceSet_iff X y (by norm_num) _).mp (by simpa using hmin_col6)⟩⟩

private lemma stdNormal_c_low_pos :
    0 < Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ)) / 16) := by
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hsq :
      (2 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ)) / 16)) ^ 2 < Real.sqrt (2 / Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
    have hpi : (1 : ℝ) / 2 < 2 / Real.pi :=
      (div_lt_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    linarith
  nlinarith [Real.sqrt_nonneg (2 / Real.pi)]

/-- Concrete non-vacuous standard-normal high-dimensional witness on `Fin 16` samples and
`Fin 2` features with `γ = 1/4`, verifying `0 < c_low`, `highDim_lInf_X_transpose_noise_probReal`,
`highDim_empirical_l1_noise_probReal`, `highDim_pivotal_cond_probReal`, and
`highDim_pivotal_adv_slowrate_probReal`. -/
theorem sparseRecovery_stdNormal_witness :
    let P : Measure (Fin 16 → ℝ) := Measure.pi fun _ : Fin 16 ↦ gaussianReal 0 1
    let X : Matrix (Fin 16) (Fin 2) ℝ := fun i j ↦ if (i : ℕ) % 2 = (j : ℕ) then 1 else -1
    let γ : ℝ := 1 / 4; let βstar : Fin 2 → ℝ := ![1, 0]
    let c_low : ℝ := Real.sqrt (2 / Real.pi) - 2 * Real.sqrt (Real.log (1 / γ) / 16)
    let δ : ℝ := 3 * Real.sqrt (2 * Real.log (2 / γ) / 16) / c_low
    0 < c_low ∧ 1 / 2 ≤ P.real {ω : Fin 16 → ℝ |
        lInfCoord (Fin 2) ((16 : ℝ)⁻¹ • (Xᵀ *ᵥ ω)) ≤ Real.sqrt (2 * Real.log (2 / γ) / 16)} ∧
      3 / 4 ≤ P.real {ω : Fin 16 → ℝ | c_low ≤ (16 : ℝ)⁻¹ * l1Coord (Fin 16) ω} ∧
      ∃ βhat : (Fin 16 → ℝ) → Fin 2 → ℝ,
        (∀ ω, IsMinOn (advRisk X (X *ᵥ βstar + ω) δ (lInfCoord (Fin 2)))
          Set.univ (βhat ω)) ∧
        1 / 4 ≤ P.real {ω : Fin 16 → ℝ |
          (16 : ℝ)⁻¹ * l2Coord (Fin 16) (X *ᵥ (βhat ω - βstar)) ^ 2 ≤
            8 * δ * l1Coord (Fin 2) βstar *
              ((16 : ℝ)⁻¹ * l1Coord (Fin 16) ω + 10 * δ * l1Coord (Fin 2) βstar)} := by
  intro P X γ βstar c_low δ
  have hindep : iIndepFun (fun (i : Fin 16) (ω : Fin 16 → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hε : ∀ i : Fin 16, HasLaw (fun ω : Fin 16 → ℝ ↦ ω i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hX : ∀ (i : Fin 16) (j : Fin 2), |X i j| ≤ (1 : ℝ) := fun i j ↦ by
    dsimp [X]; split_ifs <;> norm_num
  have h1 := highDim_lInf_X_transpose_noise_probReal hindep zero_lt_one hε X zero_le_one hX
    (γ := 1 / 4) (by norm_num) (by norm_num)
  have h2 := highDim_empirical_l1_noise_probReal hindep zero_lt_one hε
    (γ := 1 / 4) (by norm_num) (by norm_num)
  have hc_pos : 0 < c_low := stdNormal_c_low_pos
  have hδ_pos : 0 < δ := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (by positivity [Real.log_pos (show (1 : ℝ) < 2 / γ by norm_num)]))) hc_pos
  obtain ⟨βhat, hmin⟩ := Classical.axiom_of_choice
    (fun ω ↦ exists_isMinOn_advRisk_lInf X (X *ᵥ βstar + ω) hδ_pos)
  have h3 := highDim_pivotal_adv_slowrate_probReal hindep zero_lt_one hε X zero_le_one hX
    (γ := 1 / 4) (by norm_num) (by norm_num) hc_pos (by simp [δ, c_low, γ]) βstar βhat hmin
  simp only [Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_one, Real.sqrt_one, mul_one,
    one_mul] at h1 h2 h3
  exact ⟨hc_pos, (by norm_num : (1 / 2 : ℝ) ≤ 1 - 2 * (1 / 4)).trans h1,
    (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans h2, βhat, hmin,
    (by norm_num : (1 / 4 : ℝ) ≤ 1 - 3 * (1 / 4)).trans h3⟩

end Witnesses

end Papers.arxiv_2310_10807

end
