module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Papers.arxiv_2307_15350.MomentEstimation

import Mathlib.Algebra.Order.Star.Real

/-!
# Existence, Uniqueness, and Global Consistency of the Worst-Risk Minimizer

Formalization of coercivity, strict convexity, existence and uniqueness of the worst-risk
minimizer (`Theorem 1`, Part 1), and global empirical plug-in consistency
(`ae_tendsto_globalPlugInMinimizer`, `ae_tendsto_semGlobalPlugInMinimizer`) for Kennerberg and Wit
(2023), *Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v1`).

## Main declarations

- **Matrix definiteness & coercivity**: `posDef_of_posSemidef_det_ne_zero`,
  `posDef_rayleigh_lower_bound`, `quadFormOfEnvParam_posDef_coercive_nbhd`,
  `quadFormOfEnvParam_strictConvexOn`, `eventually_posDef_symMatrixOf_of_tendsto`,
  `eventually_unif_abs_sub_quadFormOfEnvParam_lt`.
- **Existence, uniqueness, and consistency (`Theorem 1`, Part 1 & global plug-in)**:
  `existsUnique_argmin_worstRiskSupOfParam`, `tendsto_of_worstRiskSupOfParam_le`,
  `tendsto_argmin_of_tendsto_envParam`, `ae_tendsto_globalPlugInMinimizer`,
  `ae_tendsto_semGlobalPlugInMinimizer`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):
- Section 4.1 / Theorem 1 (`\label{optimalregthm}`, lines 521–527) and Appendix A Part 1
  (lines 857–903): `existsUnique_argmin_worstRiskSupOfParam`, `tendsto_argmin_of_tendsto_envParam`,
  `ae_tendsto_globalPlugInMinimizer`, `ae_tendsto_semGlobalPlugInMinimizer`.

## Formalization Notes

- Global plug-in consistency (`ae_tendsto_globalPlugInMinimizer`,
  `ae_tendsto_semGlobalPlugInMinimizer`) holds for all $k \ge 1$ and $\tau \ge -1/2$; the
  constructive candidate-reduction formula in Theorem 1 (`\eqref{Bij}`, `\eqref{betaeqemp}`) is
  formalized in `Papers.arxiv_2307_15350.ConstructiveEstimator` and counterexamples for $k \ge 3$
  and $\tau \neq 0$ are given in `Papers.arxiv_2307_15350.Counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology ENNReal Function

section GlobalConsistency

variable {Ω : Type*} {p k : ℕ}

/-- A symmetric positive-semidefinite real matrix with nonzero determinant is positive definite. -/
theorem posDef_of_posSemidef_det_ne_zero {H : Matrix (Fin p) (Fin p) ℝ}
    (hPSD : H.PosSemidef) (hdet : H.det ≠ 0) : H.PosDef :=
  hPSD.posDef_iff_mulVec_injective.mpr
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det H).mpr hdet.isUnit))

/-- Rayleigh quotient lower bound: for any positive-definite real matrix `H`, there exists
`lam > 0` such that `lam * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (H *ᵥ x)` for all `x : Fin p → ℝ`. -/
theorem posDef_rayleigh_lower_bound {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    ∃ lam > 0, ∀ x : Fin p → ℝ, lam * (∑ i : Fin p, x i ^ 2) ≤ x ⬝ᵥ (H *ᵥ x) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨1, zero_lt_one, fun x ↦ by simp⟩
  · have hcont : Continuous (fun u : Fin p → ℝ ↦ u ⬝ᵥ (H *ᵥ u)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_unitSphereWeights p).exists_isMinOn
      ⟨Pi.single ⟨0, hp⟩ 1, single_one_mem_unitSphereWeights ⟨0, hp⟩⟩ hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
      rw [mem_unitSphereWeights_iff, h] at hu₀_mem
      simp at hu₀_mem
    have hlam_pos : 0 < u₀ ⬝ᵥ (H *ᵥ u₀) := by simpa using hH.dotProduct_mulVec_pos hu₀_ne
    refine ⟨u₀ ⬝ᵥ (H *ᵥ u₀), hlam_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hsum_pos : 0 < ∑ i : Fin p, x i ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀))
      let r : ℝ := √(∑ i : Fin p, x i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      have hr_sq : r ^ 2 = ∑ i : Fin p, x i ^ 2 := Real.sq_sqrt hsum_pos.le
      let u : Fin p → ℝ := r⁻¹ • x
      have hu_mem : u ∈ unitSphereWeights p := by
        rw [mem_unitSphereWeights_iff]
        have hu_sq : ∑ i : Fin p, u i ^ 2 = (r ^ 2)⁻¹ * ∑ i : Fin p, x i ^ 2 := by
          simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
        rw [hu_sq, hr_sq, inv_mul_cancel₀ hsum_pos.ne']
      have hu_min := hu₀_min hu_mem
      change u₀ ⬝ᵥ (H *ᵥ u₀) ≤ u ⬝ᵥ (H *ᵥ u) at hu_min
      have hscale : u ⬝ᵥ (H *ᵥ u) = (r ^ 2)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) := by
        simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale] at hu_min
      rw [← hr_sq]
      calc (u₀ ⬝ᵥ (H *ᵥ u₀)) * r ^ 2 ≤ ((r ^ 2)⁻¹ * (x ⬝ᵥ (H *ᵥ x))) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hu_min (sq_nonneg r)
        _ = x ⬝ᵥ (H *ᵥ x) := by
            rw [mul_assoc, mul_comm (x ⬝ᵥ (H *ᵥ x)), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2
              hr_pos.ne'), one_mul]

private lemma quadForm_abs_matrix_diff_le (A : Matrix (Fin p) (Fin p) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j| ≤ δ) (β : Fin p → ℝ) :
    |β ⬝ᵥ (A *ᵥ β)| ≤ p * δ * ∑ i : Fin p, β i ^ 2 := by
  calc |β ⬝ᵥ (A *ᵥ β)|
      ≤ ∑ i : Fin p, |β i * (A *ᵥ β) i| := by
        rw [dotProduct]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, |β i| * (δ * |β j|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, Matrix.mulVec, dotProduct, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs (fun j : Fin p ↦ A i j * β j) Finset.univ).trans
            (Finset.sum_le_sum fun j _ ↦ ?_))
          (abs_nonneg _)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
    _ = δ * ∑ i : Fin p, ∑ j : Fin p, |β i| * |β j| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ δ * ∑ i : Fin p, ∑ j : Fin p, (β i ^ 2 + β j ^ 2) / 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_) hδ
        nlinarith [sq_nonneg (|β i| - |β j|), sq_abs (β i), sq_abs (β j)]
    _ = p * δ * ∑ i : Fin p, β i ^ 2 := by
        have hhalf : ∑ i : Fin p, ∑ j : Fin p, (β i ^ 2 + β j ^ 2) / 2 =
            p * ∑ i : Fin p, β i ^ 2 := by
          have hs1 : ∑ i : Fin p, ∑ _j : Fin p, β i ^ 2 = (p : ℝ) * ∑ i : Fin p, β i ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rw [← Finset.mul_sum]
          have hs2 : ∑ _i : Fin p, ∑ j : Fin p, β j ^ 2 = (p : ℝ) * ∑ j : Fin p, β j ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
          rw [hs1, hs2]; ring
        rw [hhalf]; ring

/-- Uniform quadratic coercivity on a neighborhood of any environment parameter `θ` whose
covariance matrix `symMatrixOf θ` is positive definite. -/
theorem quadFormOfEnvParam_posDef_coercive_nbhd {θ : EnvParam p}
    (hθ : (symMatrixOf θ).PosDef) :
    ∃ lam > 0, ∃ M : ℝ, ∃ δ > 0, ∀ θ' : EnvParam p, (∀ idx, |θ' idx - θ idx| < δ) →
      ∀ β : Fin p → ℝ, lam * (∑ i : Fin p, β i ^ 2) - M ≤ quadFormOfEnvParam θ' β := by
  obtain ⟨lam₀, hlam₀, hray⟩ := posDef_rayleigh_lower_bound hθ
  let δ : ℝ := min 1 (lam₀ / (4 * ((p : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hlam₀ (by positivity))
  let Bsq : ℝ := ∑ i : Fin p, (|crossVecOf θ i| + 1) ^ 2
  let M : ℝ := (4 / lam₀) * Bsq + (|targetSqOf θ| + 1)
  refine ⟨lam₀ / 4, by linarith, M, δ, hδ_pos, fun θ' hdist β ↦ ?_⟩
  have hmat_diff : |β ⬝ᵥ ((symMatrixOf θ' - symMatrixOf θ) *ᵥ β)| ≤
      (lam₀ / 2) * ∑ i : Fin p, β i ^ 2 := by
    have hentry (i j : Fin p) : |(symMatrixOf θ' - symMatrixOf θ) i j| ≤ δ := by
      simp only [Matrix.sub_apply, symMatrixOf_apply]
      exact (hdist (Sum.inl (symIdxOf i j))).le
    refine (quadForm_abs_matrix_diff_le _ hδ_pos.le hentry β).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hpδ : (p : ℝ) * δ ≤ (p : ℝ) * (lam₀ / (4 * ((p : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg p)
    have hdiv : (p : ℝ) * (lam₀ / (4 * ((p : ℝ) + 1))) ≤ lam₀ / 2 := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [show (p : ℝ) * (lam₀ / (4 * ((p : ℝ) + 1))) =
          (lam₀ / 4) * ((p : ℝ) / ((p : ℝ) + 1)) by field_simp]
      have hfrac : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)).mpr (by linarith)
      linarith [mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ lam₀ / 4)]
    exact hpδ.trans hdiv
  have hquad_lb : (lam₀ / 2) * (∑ i : Fin p, β i ^ 2) ≤ β ⬝ᵥ (symMatrixOf θ' *ᵥ β) := by
    have hsplit : β ⬝ᵥ (symMatrixOf θ' *ᵥ β) =
        β ⬝ᵥ (symMatrixOf θ *ᵥ β) + β ⬝ᵥ ((symMatrixOf θ' - symMatrixOf θ) *ᵥ β) := by
      simp only [sub_mulVec, dotProduct_sub]; ring
    linarith [(abs_le.mp hmat_diff).1, hray β]
  have hcross_ub : |2 * (crossVecOf θ' ⬝ᵥ β)| ≤
      (lam₀ / 4) * (∑ i : Fin p, β i ^ 2) + (4 / lam₀) * Bsq := by
    have hcomp (i : Fin p) : 2 * |crossVecOf θ' i * β i| ≤
        (lam₀ / 4) * β i ^ 2 + (4 / lam₀) * (|crossVecOf θ i| + 1) ^ 2 := by
      have hbi : |crossVecOf θ' i| ≤ |crossVecOf θ i| + 1 := by
        have h1 : |crossVecOf θ' i - crossVecOf θ i| ≤ 1 := by
          rw [crossVecOf_apply, crossVecOf_apply]
          exact (hdist (Sum.inr (Sum.inl i))).le.trans (min_le_left _ _)
        linarith [abs_sub_abs_le_abs_sub (crossVecOf θ' i) (crossVecOf θ i)]
      have hsq : 0 ≤ (√(lam₀ / 4) * |β i| - √(4 / lam₀) * |crossVecOf θ' i|) ^ 2 := sq_nonneg _
      have hprod : √(lam₀ / 4) * √(4 / lam₀) = 1 := by
        rw [← Real.sqrt_mul (by linarith), show (lam₀ / 4) * (4 / lam₀) = 1 by field_simp,
          Real.sqrt_one]
      have h2ab : 2 * (|crossVecOf θ' i| * |β i|) ≤
          (lam₀ / 4) * β i ^ 2 + (4 / lam₀) * (crossVecOf θ' i) ^ 2 := by
        have heq : (√(lam₀ / 4) * |β i| - √(4 / lam₀) * |crossVecOf θ' i|) ^ 2 =
            (lam₀ / 4) * β i ^ 2 - 2 * (√(lam₀ / 4) * √(4 / lam₀)) * (|crossVecOf θ' i| * |β i|) +
              (4 / lam₀) * (crossVecOf θ' i) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity),
            sq_abs, sq_abs]
          ring
        rw [heq, hprod, mul_one] at hsq
        linarith
      have hsq_b : (crossVecOf θ' i) ^ 2 ≤ (|crossVecOf θ i| + 1) ^ 2 := by
        rw [← sq_abs (crossVecOf θ' i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbi 2
      rw [abs_mul, mul_comm |crossVecOf θ' i| |β i|]
      linarith [mul_le_mul_of_nonneg_left hsq_b (by positivity : 0 ≤ 4 / lam₀)]
    calc |2 * (crossVecOf θ' ⬝ᵥ β)| = 2 * |crossVecOf θ' ⬝ᵥ β| := by
          rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * ∑ i : Fin p, |crossVecOf θ' i * β i| := by
          rw [dotProduct]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ = ∑ i : Fin p, 2 * |crossVecOf θ' i * β i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin p, ((lam₀ / 4) * β i ^ 2 + (4 / lam₀) * (|crossVecOf θ i| + 1) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (lam₀ / 4) * (∑ i : Fin p, β i ^ 2) + (4 / lam₀) * Bsq := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Bsq]
  have hc_lb : -(|targetSqOf θ| + 1) ≤ targetSqOf θ' := by
    have h1 : |targetSqOf θ' - targetSqOf θ| ≤ 1 := by
      rw [targetSqOf_def, targetSqOf_def]
      exact (hdist (Sum.inr (Sum.inr ()))).le.trans (min_le_left _ _)
    linarith [abs_le.mp h1, neg_abs_le (targetSqOf θ)]
  rw [quadFormOfEnvParam_def]
  linarith [(abs_le.mp hcross_ub).2]

/-- A quadratic risk form with positive-definite Hessian is strictly convex on `ℝ^p`. -/
theorem quadFormOfEnvParam_strictConvexOn {θ : EnvParam p} (hθ : (symMatrixOf θ).PosDef) :
    StrictConvexOn ℝ Set.univ (quadFormOfEnvParam θ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsym : (symMatrixOf θ).IsSymm := symMatrixOf_isSymm θ
  have hdiff : a * quadFormOfEnvParam θ x + b * quadFormOfEnvParam θ y -
      quadFormOfEnvParam θ (a • x + b • y) =
      (a * b) * ((x - y) ⬝ᵥ (symMatrixOf θ *ᵥ (x - y))) := by
    have hxy_sym : x ⬝ᵥ (symMatrixOf θ *ᵥ y) = y ⬝ᵥ (symMatrixOf θ *ᵥ x) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
    have ha1 : a = 1 - b := by linarith
    simp only [quadFormOfEnvParam_def, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_sub, dotProduct_add, dotProduct_smul, dotProduct_sub, add_dotProduct,
      sub_dotProduct, smul_dotProduct, hxy_sym]
    rw [ha1]; ring
  have hpos : 0 < (a * b) * ((x - y) ⬝ᵥ (symMatrixOf θ *ᵥ (x - y))) := by
    refine mul_pos (mul_pos ha hb) ?_
    simpa only [star_trivial] using hθ.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
  simp only [smul_eq_mul]
  linarith

private lemma strictConvexOn_finset_sup' {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) {s : Set (Fin p → ℝ)} (hs : Convex ℝ s)
    {f : ι → (Fin p → ℝ) → ℝ} (hf : ∀ i, StrictConvexOn ℝ s (f i)) :
    StrictConvexOn ℝ s (fun x ↦ Finset.univ.sup' hne fun i ↦ f i x) := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ f i (a • x + b • y)
  change Finset.univ.sup' hne (fun i ↦ f i (a • x + b • y)) < _
  rw [hi₀]
  have hlt : f i₀ (a • x + b • y) < a • f i₀ x + b • f i₀ y := (hf i₀).2 hx hy hxy ha hb hab
  have hle_x := Finset.le_sup' (fun i ↦ f i x) (Finset.mem_univ i₀)
  have hle_y := Finset.le_sup' (fun i ↦ f i y) (Finset.mem_univ i₀)
  simp only [smul_eq_mul] at hlt ⊢
  nlinarith

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hcont_t : Continuous (fun x ↦ t.sup' ht fun i ↦ f i x) :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ (insert a t).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := by
        funext x; apply le_antisymm
        · refine Finset.sup'_le hs _ fun i hi ↦ ?_
          rcases Finset.mem_insert.mp hi with rfl | hit
          · exact le_max_left _ _
          · exact le_max_of_le_right (Finset.le_sup' (fun j ↦ f j x) hit)
        · refine max_le (Finset.le_sup' (fun j ↦ f j x) (Finset.mem_insert_self a t)) ?_
          exact Finset.sup'_le ht _ fun i hit ↦
            Finset.le_sup' (fun j ↦ f j x) (Finset.mem_insert_of_mem hit)
      rw [heq]; exact (hf a (Finset.mem_insert_self a t)).max hcont_t
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- **Existence and uniqueness of the worst-risk minimizer (`Theorem 1, Part 1`)**: for any
`k ≥ 1`, `0 ≤ 1 + τ` (in particular `τ ≥ -1/2`), if `(1 + τ) G_i - τ G_0` is positive definite for
every shifted environment `i`, then `worstRiskSupOfParam τ θ₀ θ hk` has a unique global minimizer
on `ℝ^p`. -/
theorem existsUnique_argmin_worstRiskSupOfParam {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (hpd : ∀ i : Fin k, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef) :
    ∃! β : Fin p → ℝ, IsMinOn (worstRiskSupOfParam τ θ₀ θ hk) Set.univ β := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let f := worstRiskSupOfParam τ θ₀ θ hk
  have hf_eq : f = fun x ↦ Finset.univ.sup' hne
      (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) x) :=
    funext fun x ↦ worstRiskSupOfParam_eq_sup hτ θ₀ θ hk x
  have hsc : StrictConvexOn ℝ Set.univ f := by
    rw [hf_eq]
    exact strictConvexOn_finset_sup' hne convex_univ fun i ↦
      quadFormOfEnvParam_strictConvexOn (hpd i)
  have hcont : Continuous f := by
    rw [hf_eq]
    refine continuous_finset_sup' hne fun i _ ↦ ?_
    change Continuous fun β ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec]; fun_prop
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨lam, hlam, M, δ, hδ, hcoerc⟩ := quadFormOfEnvParam_posDef_coercive_nbhd (hpd i₀)
  have hcoerc0 (β : Fin p → ℝ) : lam * (∑ r : Fin p, β r ^ 2) - M ≤
      quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i₀)) β :=
    hcoerc _ (fun idx ↦ by simpa only [sub_self, abs_zero] using hδ) β
  let Rsq : ℝ := max 1 ((f 0 + M + 1) / lam)
  let K : Set (Fin p → ℝ) := {β : Fin p → ℝ | ∀ r : Fin p, |β r| ≤ √Rsq}
  have hK_eq : K = Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (-√Rsq) √Rsq := by
    ext β
    simp only [K, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, abs_le]
  have hK_comp : IsCompact K := hK_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0K : (0 : Fin p → ℝ) ∈ K := fun _ ↦ by simp [Real.sqrt_nonneg]
  obtain ⟨β₀, hβ₀_K, hβ₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hex : IsMinOn f Set.univ β₀ := by
    intro β _
    by_cases hβK : β ∈ K
    · exact hβ₀_min hβK
    · have hnot : ∃ r : Fin p, √Rsq < |β r| := by
        simpa only [K, Set.mem_ofPred_eq, not_forall, not_le] using hβK
      obtain ⟨r₀, hr₀⟩ := hnot
      have hRsq_pos : 0 < Rsq := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hsum_gt : Rsq ≤ ∑ r : Fin p, β r ^ 2 := by
        have h1 : Rsq < β r₀ ^ 2 := by
          nlinarith [Real.sq_sqrt hRsq_pos.le, Real.sqrt_nonneg Rsq, sq_abs (β r₀)]
        exact h1.le.trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
      have hge_f0 : f 0 + 1 ≤ f β := by
        have hle1 : quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i₀)) β ≤ f β := by
          rw [show f β = Finset.univ.sup' hne
              (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β) from
            worstRiskSupOfParam_eq_sup hτ θ₀ θ hk β]
          exact Finset.le_sup' (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β)
            (Finset.mem_univ i₀)
        have hle2 : f 0 + 1 ≤ lam * Rsq - M := by
          have h1 : (f 0 + M + 1) / lam ≤ Rsq := le_max_right _ _
          have := mul_le_mul_of_nonneg_left h1 hlam.le
          rw [mul_div_cancel₀ _ hlam.ne'] at this
          linarith
        have hle3 : lam * Rsq - M ≤ lam * (∑ r : Fin p, β r ^ 2) - M := by
          linarith [mul_le_mul_of_nonneg_left hsum_gt hlam.le]
        linarith [hcoerc0 β]
      exact le_trans (hβ₀_min h0K) (by linarith)
  refine ⟨β₀, hex, fun β₁ hβ₁ ↦ ?_⟩
  by_contra hne_β
  have hmid_val : f ((2⁻¹ : ℝ) • β₁ + (2⁻¹ : ℝ) • β₀) < (2⁻¹ : ℝ) • f β₁ + (2⁻¹ : ℝ) • f β₀ :=
    hsc.2 (Set.mem_univ β₁) (Set.mem_univ β₀) hne_β (by norm_num) (by norm_num) (by norm_num)
  have hmin1 : f β₀ ≤ f ((2⁻¹ : ℝ) • β₁ + (2⁻¹ : ℝ) • β₀) := hex (Set.mem_univ _)
  have hmin2 : f β₁ ≤ f β₀ := hβ₁ (Set.mem_univ β₀)
  have hmin3 : f β₀ ≤ f β₁ := hex (Set.mem_univ β₁)
  simp only [smul_eq_mul] at hmid_val
  linarith

/-- Open persistence of positive definiteness for `symMatrixOf` under parameter convergence. -/
theorem eventually_posDef_symMatrixOf_of_tendsto {ι : Type*} {l : Filter ι}
    {θ : EnvParam p} (hpd : (symMatrixOf θ).PosDef) {θ_n : ι → EnvParam p}
    (htend : Tendsto θ_n l (𝓝 θ)) :
    ∀ᶠ n in l, (symMatrixOf (θ_n n)).PosDef := by
  obtain ⟨lam_i, hlam_i, hray_i⟩ := posDef_rayleigh_lower_bound hpd
  let δ_i : ℝ := min 1 (lam_i / (2 * ((p : ℝ) + 1)))
  have hδ_i : 0 < δ_i := lt_min zero_lt_one (div_pos hlam_i (by positivity))
  have hclose := (eventually_all_finset (Finset.univ : Finset (EnvParamIdx p))).mpr
    fun idx _ ↦ Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp htend) idx) δ_i hδ_i
  refine hclose.mono fun n hn ↦ ?_
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (symMatrixOf_isSymm _)) fun x hx ↦ ?_
  have hentry (u v : Fin p) : |(symMatrixOf (θ_n n) - symMatrixOf θ) u v| ≤ δ_i := by
    simp only [Matrix.sub_apply, symMatrixOf_apply]
    exact (hn (Sum.inl (symIdxOf u v)) (Finset.mem_univ _)).le
  have hdiff := quadForm_abs_matrix_diff_le _ hδ_i.le hentry x
  have hpd_d : (p : ℝ) * δ_i ≤ lam_i / 2 := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    calc (p : ℝ) * δ_i ≤ (p : ℝ) * (lam_i / (2 * ((p : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg p)
      _ = (lam_i / 2) * ((p : ℝ) / ((p : ℝ) + 1)) := by field_simp
      _ ≤ lam_i / 2 := by
          have hfrac : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)).mpr (by linarith)
          linarith [mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ lam_i / 2)]
  have hsum_pos : 0 < ∑ r : Fin p, x r ^ 2 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hr₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
  have hsplit : x ⬝ᵥ (symMatrixOf (θ_n n) *ᵥ x) =
      x ⬝ᵥ (symMatrixOf θ *ᵥ x) +
      x ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ x) := by
    simp only [sub_mulVec, dotProduct_sub]; ring
  simp only [star_trivial]
  rw [hsplit]
  have h1 := hray_i x
  have h2 : |x ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ x)| ≤
      (lam_i / 2) * ∑ r : Fin p, x r ^ 2 :=
    hdiff.trans (mul_le_mul_of_nonneg_right hpd_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith [(abs_le.mp h2).1, mul_pos (by linarith : 0 < lam_i / 2) hsum_pos]

/-- Uniform convergence of quadratic risk forms on any coordinate box `∀ r, |β r| ≤ R` when
environment parameters converge along filter `l`. -/
theorem eventually_unif_abs_sub_quadFormOfEnvParam_lt {ι : Type*} {l : Filter ι}
    {θ : EnvParam p} {θ_n : ι → EnvParam p} (htend : Tendsto θ_n l (𝓝 θ))
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in l, ∀ β : Fin p → ℝ, (∀ r : Fin p, |β r| ≤ R) →
      |quadFormOfEnvParam (θ_n n) β - quadFormOfEnvParam θ β| < α := by
  let D_p : ℝ := (p : ℝ) ^ 2 * R ^ 2 + 2 * (p : ℝ) * R + 1
  have hD_pos : 0 < D_p := by positivity
  have hclose := (eventually_all_finset (Finset.univ : Finset (EnvParamIdx p))).mpr
    fun idx _ ↦ Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp htend) idx)
      (α / D_p) (div_pos hα hD_pos)
  refine hclose.mono fun n hn β hbox ↦ ?_
  let δ' := α / D_p
  have h1 : |β ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ β)| ≤ (p : ℝ) ^ 2 * R ^ 2 * δ' := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : Fin p, |β u * ∑ v : Fin p,
            (symMatrixOf (θ_n n) u v - symMatrixOf θ u v) * β v|
        ≤ ∑ u : Fin p, ∑ v : Fin p, R * (δ' * R) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [abs_mul]
          refine (mul_le_mul (hbox u) (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _) hR.le).trans ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ hR.le
          have hmat : |symMatrixOf (θ_n n) u v - symMatrixOf θ u v| ≤ δ' := by
            simp only [symMatrixOf_apply]
            exact (hn (Sum.inl (symIdxOf u v)) (Finset.mem_univ _)).le
          exact mul_le_mul hmat (hbox v) (abs_nonneg _) (div_pos hα hD_pos).le
      _ = (p : ℝ) ^ 2 * R ^ 2 * δ' := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have h2 : |2 * ((crossVecOf (θ_n n) - crossVecOf θ) ⬝ᵥ β)| ≤ 2 * (p : ℝ) * R * δ' := by
    rw [abs_mul, abs_of_pos two_pos, dotProduct]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
    calc 2 * ∑ u : Fin p, |(crossVecOf (θ_n n) u - crossVecOf θ u) * β u|
        ≤ 2 * ∑ _u : Fin p, δ' * R := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) zero_le_two
          rw [abs_mul, crossVecOf_apply, crossVecOf_apply]
          exact mul_le_mul (hn (Sum.inr (Sum.inl u)) (Finset.mem_univ _)).le (hbox u)
            (abs_nonneg _) (div_pos hα hD_pos).le
      _ = 2 * (p : ℝ) * R * δ' := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have h3 : |targetSqOf (θ_n n) - targetSqOf θ| < δ' := by
    rw [targetSqOf_def, targetSqOf_def]
    exact hn (Sum.inr (Sum.inr ())) (Finset.mem_univ _)
  have hqdiff : quadFormOfEnvParam (θ_n n) β - quadFormOfEnvParam θ β =
      β ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ β) -
        2 * ((crossVecOf (θ_n n) - crossVecOf θ) ⬝ᵥ β) +
        (targetSqOf (θ_n n) - targetSqOf θ) := by
    simp only [quadFormOfEnvParam_def, sub_mulVec, dotProduct_sub, sub_dotProduct]; ring
  rw [hqdiff]
  calc |β ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ β) -
          2 * ((crossVecOf (θ_n n) - crossVecOf θ) ⬝ᵥ β) +
          (targetSqOf (θ_n n) - targetSqOf θ)|
      ≤ |β ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ β) -
          2 * ((crossVecOf (θ_n n) - crossVecOf θ) ⬝ᵥ β)| +
          |targetSqOf (θ_n n) - targetSqOf θ| := abs_add_le _ _
    _ ≤ |β ⬝ᵥ ((symMatrixOf (θ_n n) - symMatrixOf θ) *ᵥ β)| +
          |2 * ((crossVecOf (θ_n n) - crossVecOf θ) ⬝ᵥ β)| +
          |targetSqOf (θ_n n) - targetSqOf θ| := add_le_add (abs_sub _ _) le_rfl
    _ < α := by
        have heq : (p : ℝ) ^ 2 * R ^ 2 * δ' + 2 * (p : ℝ) * R * δ' + δ' = D_p * δ' := by
          dsimp [D_p]; ring
        have hmul : D_p * δ' = α := mul_div_cancel₀ _ hD_pos.ne'
        linarith

/-- **Near-minimizer convergence under parameter convergence**: any family `S_n n` whose
worst-risk values eventually lie within `δ` of the population minimum `f(β*)` (for every `δ > 0`)
converges uniformly in Euclidean distance to `β*`. -/
theorem tendsto_of_worstRiskSupOfParam_le {ι : Type*} {l : Filter ι} {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    {θ₀ : EnvParam p} {θ : Fin k → EnvParam p} (hk : 0 < k)
    (hpd : ∀ i : Fin k, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    {β_star : Fin p → ℝ} (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ hk) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin k → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀)) (htend : ∀ i : Fin k, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i)))
    {S_n : ι → Set (Fin p → ℝ)}
    (hle : ∀ δ > 0, ∀ᶠ n in l, ∀ β ∈ S_n n,
      worstRiskSupOfParam τ (θ₀_n n) (θ_n n) hk β ≤
        worstRiskSupOfParam τ θ₀ θ hk β_star + δ) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ β ∈ S_n n, euclidDist β β_star < ε := by
  intro ε hε
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let f := worstRiskSupOfParam τ θ₀ θ hk
  let f_n := fun n ↦ worstRiskSupOfParam τ (θ₀_n n) (θ_n n) hk
  have hshifted_tend (i : Fin k) :
      Tendsto (fun n ↦ shiftedEnvParam τ (θ₀_n n) (θ_n n i)) l
        (𝓝 (shiftedEnvParam τ θ₀ (θ i))) := by
    rw [tendsto_pi_nhds]; intro idx
    simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (htend i)) idx)).sub
      (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp htend₀) idx))
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨lam, hlam, M, δ, hδ_pos, hcoerc⟩ := quadFormOfEnvParam_posDef_coercive_nbhd (hpd i₀)
  have hev_coerc : ∀ᶠ n in l, ∀ β : Fin p → ℝ,
      lam * (∑ r : Fin p, β r ^ 2) - M ≤ f_n n β := by
    have hclose := (eventually_all_finset (Finset.univ : Finset (EnvParamIdx p))).mpr
      fun idx _ ↦ Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp (hshifted_tend i₀)) idx) δ hδ_pos
    exact hclose.mono fun n hn β ↦
      (hcoerc _ (fun idx ↦ hn idx (Finset.mem_univ idx)) β).trans <| by
        rw [show f_n n β = Finset.univ.sup' hne
            (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n i)) β) from
          worstRiskSupOfParam_eq_sup hτ (θ₀_n n) (θ_n n) hk β]
        exact Finset.le_sup' (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n i)) β)
          (Finset.mem_univ i₀)
  let R : ℝ := max (√((f β_star + M + 2) / lam) + 1) (euclidDist β_star 0 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B_R : Set (Fin p → ℝ) := {β | euclidDist β 0 ≤ R}
  let Shell : Set (Fin p → ℝ) := {β | euclidDist β 0 ≤ R ∧ ε ≤ euclidDist β β_star}
  have hB_sub : B_R ⊆ Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (-R) R := fun β hβ r _ ↦ by
    have h1 : |β r| ≤ euclidDist β 0 := by
      rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      refine Real.sqrt_le_sqrt ?_
      simpa only [Pi.zero_apply, sub_zero] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (β j)) (Finset.mem_univ r)
    exact abs_le.mp (h1.trans hβ)
  have hcont_dist (z : Fin p → ℝ) : Continuous (fun β : Fin p → ℝ ↦ euclidDist β z) := by
    simp only [euclidDist_eq_sqrt]; fun_prop
  have hB_closed : IsClosed B_R := isClosed_le (hcont_dist 0) continuous_const
  have hB_comp : IsCompact B_R :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hB_closed hB_sub
  have hShell_closed : IsClosed Shell :=
    hB_closed.inter (isClosed_le continuous_const (hcont_dist β_star))
  have hShell_comp : IsCompact Shell :=
    hB_comp.of_isClosed_subset hShell_closed fun _ h ↦ h.1
  have hcont_f : Continuous f := by
    rw [show f = fun x ↦ Finset.univ.sup' hne
        (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) x) from
      funext fun x ↦ worstRiskSupOfParam_eq_sup hτ θ₀ θ hk x]
    refine continuous_finset_sup' hne fun i _ ↦ ?_
    change Continuous fun β ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec]; fun_prop
  have huniq_eq : ∀ β : Fin p → ℝ, IsMinOn f Set.univ β → β = β_star := fun β hβ ↦ by
    obtain ⟨β₀, -, hunique⟩ := existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ hk hpd
    exact (hunique β hβ).trans (hunique β_star huniq).symm
  have hgap : ∃ η > 0, ∀ β ∈ Shell, f β_star + η ≤ f β := by
    by_cases hShell_ne : Shell.Nonempty
    · obtain ⟨β_sh, hβ_sh_mem, hβ_sh_min⟩ :=
        hShell_comp.exists_isMinOn hShell_ne hcont_f.continuousOn
      have hne_star : β_sh ≠ β_star := fun heq ↦ by
        have := hβ_sh_mem.2; rw [heq, euclidDist_self] at this; linarith
      have hlt_sh : f β_star < f β_sh := lt_of_le_of_ne (huniq (Set.mem_univ β_sh))
        fun heq ↦ hne_star (huniq_eq β_sh fun y _ ↦ heq ▸ huniq (Set.mem_univ y))
      exact ⟨f β_sh - f β_star, sub_pos.mpr hlt_sh, fun β hβ ↦ by
        have hmin_sh : f β_sh ≤ f β := hβ_sh_min hβ
        linarith⟩
    · exact ⟨1, zero_lt_one, fun β hβ ↦ (hShell_ne ⟨β, hβ⟩).elim⟩
  obtain ⟨η, hη_pos, hη_shell⟩ := hgap
  let α : ℝ := min (η / 3) (1 / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hbound_x (i : Fin p) : ∀ β ∈ B_R, |β i| ≤ R := fun β hβ ↦
    abs_le.mpr (hB_sub hβ i (Set.mem_univ i))
  have hunif_i (i : Fin k) : ∀ᶠ n in l, ∀ β ∈ B_R,
      |quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n i)) β -
        quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β| < α :=
    (eventually_unif_abs_sub_quadFormOfEnvParam_lt (hshifted_tend i) hR_pos hα_pos).mono
      fun _ hn β hβ ↦ hn β fun r ↦ hbound_x r β hβ
  have hunif_f : ∀ᶠ n in l, ∀ β ∈ B_R, |f_n n β - f β| < α := by
    refine ((eventually_all_finset (Finset.univ : Finset (Fin k))).mpr fun i _ ↦
      hunif_i i).mono fun n hn β hβ ↦ ?_
    rw [abs_lt]
    rw [show f β = Finset.univ.sup' hne
        (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β) from
      worstRiskSupOfParam_eq_sup hτ θ₀ θ hk β,
      show f_n n β = Finset.univ.sup' hne
        (fun i ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n i)) β) from
      worstRiskSupOfParam_eq_sup hτ (θ₀_n n) (θ_n n) hk β]
    constructor
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne
        fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ j)) β
      rw [hi]
      have hle' := Finset.le_sup'
        (fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n j)) β) (Finset.mem_univ i)
      linarith [(abs_lt.mp (hn i (Finset.mem_univ i) β hβ)).1]
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne
        fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n j)) β
      rw [hi]
      have hle' := Finset.le_sup'
        (fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ j)) β) (Finset.mem_univ i)
      linarith [(abs_lt.mp (hn i (Finset.mem_univ i) β hβ)).2]
  filter_upwards [hev_coerc, hunif_f, hle α hα_pos] with n hco_n hunif_n hfn_le β hβ_mem
  have hfn_β : f_n n β ≤ f β_star + α := hfn_le β hβ_mem
  have hβ_in_B : β ∈ B_R := by
    by_contra hnot
    have hgt : R < euclidDist β 0 := lt_of_not_ge hnot
    have hsq_gt : R ^ 2 < ∑ r : Fin p, β r ^ 2 := by
      rw [euclidDist_eq_sqrt] at hgt
      have := pow_lt_pow_left₀ hgt hR_pos.le two_ne_zero
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      simpa [sub_zero] using this
    have hge_R : √((f β_star + M + 2) / lam) ≤ R :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hR2 : (f β_star + M + 2) / lam ≤ R ^ 2 := by
      by_cases hnon : 0 ≤ (f β_star + M + 2) / lam
      · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge_R 2
        rwa [Real.sq_sqrt hnon] at this
      · exact le_trans (not_le.mp hnon).le (sq_nonneg R)
    have hco : f β_star + 2 ≤ lam * (∑ r : Fin p, β r ^ 2) - M := by
      have := mul_le_mul_of_nonneg_left (hR2.trans hsq_gt.le) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne'] at this
      linarith
    have hfn_ge := hco.trans (hco_n β)
    have hα1 : α ≤ 1 / 2 := min_le_right _ _
    linarith
  by_contra hfar
  have hsh : β ∈ Shell := ⟨hβ_in_B, le_of_not_gt hfar⟩
  have h1 := hη_shell β hsh
  have h2 := (abs_lt.mp (hunif_n β hβ_in_B)).1
  have hα2 : α ≤ η / 3 := min_le_left _ _
  linarith

/-- **Deterministic global plug-in consistency**: under the hypotheses of
`existsUnique_argmin_worstRiskSupOfParam`, if `(θ₀_n, θ_n)` converges to `(θ₀, θ)` along a
filter `l`, then eventually empirical minimizers exist and every selection converges in Euclidean
distance to the unique population minimizer `β*`. -/
theorem tendsto_argmin_of_tendsto_envParam {ι : Type*} {l : Filter ι} {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    {θ₀ : EnvParam p} {θ : Fin k → EnvParam p} (hk : 0 < k)
    (hpd : ∀ i : Fin k, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    {β_star : Fin p → ℝ} (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ hk) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin k → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀)) (htend : ∀ i : Fin k, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i))) :
    (∀ᶠ n in l, (worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) hk).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ β ∈ worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) hk,
        euclidDist β β_star < ε := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hshifted_tend (i : Fin k) :
      Tendsto (fun n ↦ shiftedEnvParam τ (θ₀_n n) (θ_n n i)) l
        (𝓝 (shiftedEnvParam τ θ₀ (θ i))) := by
    rw [tendsto_pi_nhds]; intro idx
    simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (htend i)) idx)).sub
      (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp htend₀) idx))
  have hpd_n (i : Fin k) :
      ∀ᶠ n in l, (symMatrixOf (shiftedEnvParam τ (θ₀_n n) (θ_n n i))).PosDef :=
    eventually_posDef_symMatrixOf_of_tendsto (hpd i) (hshifted_tend i)
  have hnonempty : ∀ᶠ n in l, (worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) hk).Nonempty := by
    refine ((eventually_all_finset (Finset.univ : Finset (Fin k))).mpr fun i _ ↦
      hpd_n i).mono fun n hpn ↦ ?_
    obtain ⟨β, hβ, -⟩ := existsUnique_argmin_worstRiskSupOfParam hτ (θ₀_n n) (θ_n n) hk
      fun i ↦ hpn i (Finset.mem_univ i)
    exact ⟨β, hβ⟩
  refine ⟨hnonempty, tendsto_of_worstRiskSupOfParam_le hτ hk hpd huniq htend₀ htend fun δ hδ ↦ ?_⟩
  have hq_cont : Continuous (fun θ' : EnvParam p ↦ quadFormOfEnvParam θ' β_star) := by
    simp only [quadFormOfEnvParam_def, dotProduct, Matrix.mulVec, symMatrixOf_apply,
      crossVecOf_apply, targetSqOf_def]
    fun_prop
  have hval_i (i : Fin k) : ∀ᶠ n in l,
      quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n i)) β_star <
        quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ i)) β_star + δ := by
    have ht := hq_cont.continuousAt.tendsto.comp (hshifted_tend i)
    exact (Metric.tendsto_nhds.mp ht δ hδ).mono fun _ h ↦ by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using h)).2]
  refine ((eventually_all_finset (Finset.univ : Finset (Fin k))).mpr fun i _ ↦
    hval_i i).mono fun n hn β hβ_min ↦ ?_
  have hfn_β : worstRiskSupOfParam τ (θ₀_n n) (θ_n n) hk β ≤
      worstRiskSupOfParam τ (θ₀_n n) (θ_n n) hk β_star :=
    (mem_worstRiskMinimizersOfParam_iff _ _ _ _ _).mp hβ_min β_star
  have hstar_le : worstRiskSupOfParam τ (θ₀_n n) (θ_n n) hk β_star <
      worstRiskSupOfParam τ θ₀ θ hk β_star + δ := by
    rw [worstRiskSupOfParam_eq_sup hτ, worstRiskSupOfParam_eq_sup hτ]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne
      fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ (θ₀_n n) (θ_n n j)) β_star
    rw [hi]
    have hle_sup := Finset.le_sup' (fun j ↦ quadFormOfEnvParam (shiftedEnvParam τ θ₀ (θ j)) β_star)
      (Finset.mem_univ i)
    linarith [hn i (Finset.mem_univ i)]
  linarith

/-- **Global plug-in consistency (`Theorem 1`, arbitrary `k ≥ 1`, `τ ≥ -1/2`)**:
under positive definiteness of `(1 + τ) G^i - τ G^O` for all `i`, empirical global minimizers
exist eventually almost surely and converge in Euclidean distance to the unique population
worst-risk minimizer `β*` as `min_e n_e → ∞` (without assuming cross-environment independence). -/
theorem ae_tendsto_globalPlugInMinimizer [MeasurableSpace Ω] {μ : Measure Ω}
    (hk : 0 < k) {τ : ℝ} (hτ : 0 ≤ 1 + τ)
    {Y_samp : Fin (k + 1) → ℕ → Ω → ℝ} {X_samp : Fin (k + 1) → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : ∀ i : Fin k,
      (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) hk) Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin (k + 1) → ℕ in atTop,
          (worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω) hk).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin (k + 1) → ℕ in atTop,
          ∀ β ∈ worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω) hk,
            euclidDist β β_star < ε := by
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ := fun i : Fin k ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ := existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ hk hpd
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  have ht₀ : Tendsto (fun n : Fin (k + 1) → ℕ ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
      atTop (𝓝 θ₀) := (tendsto_pi_nhds.mp hω) 0
  have ht (i : Fin k) : Tendsto
      (fun n : Fin (k + 1) → ℕ ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
      atTop (𝓝 (θ i)) := (tendsto_pi_nhds.mp hω) i.succ
  exact tendsto_argmin_of_tendsto_envParam hτ hk hpd hβ_min ht₀ ht

/-- **SEM specialization of global plug-in consistency (`Theorem 1`, arbitrary `k ≥ 1`,
`τ ≥ -1/2`)**: if population environments arise from the SEM `(B, ε, A_i)` with invertible
difference covariance matrices `det(G^i - G^O) ≠ 0`, then `worstRiskMinimizers` is a singleton
`{β*}` and empirical global plug-in minimizers converge almost surely to `β*`. -/
theorem ae_tendsto_semGlobalPlugInMinimizer [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hk : 0 < k) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin k → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet : ∀ i : Fin k,
      (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin (k + 1) → ℕ → Ω → ℝ} {X_samp : Fin (k + 1) → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin k, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) hk)
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin (k + 1) → ℕ in atTop,
          (worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω) hk).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin (k + 1) → ℕ in atTop,
          ∀ β ∈ worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω) hk,
            euclidDist β β_star < ε := by
  have hY : ∀ e, MemLp (Y_samp e 0) 2 μ := fun e ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.1]; exact hY₀
    · rw [(hdist_i i).1]; exact hY_env i
  have hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ := fun e j ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.2]; exact hX₀ j
    · rw [(hdist_i i).2]; exact hX_env i j
  have hpd : ∀ i : Fin k,
      (symMatrixOf (shiftedEnvParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef := fun i ↦ by
    simp only [symMatrixOf_shiftedEnvParam, symMatrixOf_popEnvParam, hdist₀.2, (hdist_i i).2]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX_env i) (hlaw i)
      (hce i)
    exact sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd (hdet i)) hτ
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_globalPlugInMinimizer hk (by linarith) hY hX hindep hident hpd
  have hobj_eq (β : Fin p → ℝ) :
      worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) hk β =
      worstRiskSup τ
        (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
        (fun i ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
          (semCovariate (semSolution B (ε_env i) (A_env i)))) hk β := by
    have h0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
        predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β := by
      rw [hdist₀.1, hdist₀.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
    have hi (i : Fin k) :
        quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
          predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i))) β := by
      rw [(hdist_i i).1, (hdist_i i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
    simp only [worstRiskSupOfParam_def, worstRiskSup_def, h0, hi]
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

end GlobalConsistency

end Papers.arxiv_2307_15350
